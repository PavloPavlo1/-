// Віджет графіків відключень світла — Прикарпаттяобленерго (be-svitlo.oe.if.ua)
// Чистий Win32 + WinHTTP + GDI, без фреймворків. Один таймер логіки, без фонових опитувань:
// мережа використовується лише у вікні оновлення. Час береться з годинника ПК.
// Анімація (таймер ~25 к/с) працює ТІЛЬКИ коли вікно видиме; у треї — повний спокій.
#![windows_subsystem = "windows"]
#![allow(dead_code)]

use serde_json::Value;
use std::cell::RefCell;
use std::ffi::c_void;
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicU32, Ordering::Relaxed};
use windows_sys::Win32::Foundation::*;
use windows_sys::Win32::Graphics::Dwm::DwmSetWindowAttribute;
use windows_sys::Win32::Graphics::Gdi::*;
use windows_sys::Win32::Networking::WinHttp::*;
use windows_sys::Win32::System::LibraryLoader::GetModuleHandleW;
use windows_sys::Win32::System::SystemInformation::{GetLocalTime, GetTickCount64};
use windows_sys::Win32::System::Threading::CreateMutexW;
use windows_sys::Win32::UI::Input::KeyboardAndMouse::{GetFocus, SetFocus};
use windows_sys::Win32::UI::Shell::*;
use windows_sys::Win32::UI::WindowsAndMessaging::*;

const HOST: &str = "be-svitlo.oe.if.ua";
const PATH: &str = "/schedule-by-search";
const PRE: i64 = 180; // секунд: вікно підключення перед моментом оновлення

const WM_FETCHED: u32 = WM_APP + 1;
const WM_TRAY: u32 = WM_APP + 2;
const TIMER_ID: usize = 1; // таймер логіки (розумний, рідкісний)
const ANIM_ID: usize = 2; // таймер анімації (лише коли вікно видиме)
const CLASS_NAME: &str = "OutageWidgetWnd";

const CW: i32 = 420; // розмір клієнтської області
const CH: i32 = 500;

// поля вводу (native EDIT)
const A_ADDR: usize = 0;
const A_INT: usize = 1;
const A_WARN: usize = 2;
const ZERO: AtomicIsize = AtomicIsize::new(0);
static HW: [AtomicIsize; 3] = [ZERO; 3];
// шрифти
const F_SM: usize = 0;
const F_MD: usize = 1;
const F_MDB: usize = 2;
const F_LG: usize = 3;
const F_TITLE: usize = 4;
const F_ICON: usize = 5;
const F_SYM: usize = 6;
static FONTS: [AtomicIsize; 7] = [ZERO; 7];
static INPUT_BRUSH: AtomicIsize = AtomicIsize::new(0);

static TRAY_OK: AtomicBool = AtomicBool::new(false);
static TRAY_ERR: AtomicU32 = AtomicU32::new(0);
static TASKBAR_MSG: AtomicU32 = AtomicU32::new(0);

fn hw(i: usize) -> HWND {
    HW[i].load(Relaxed) as HWND
}

fn w(s: &str) -> Vec<u16> {
    s.encode_utf16().chain(std::iter::once(0)).collect()
}

fn get_text(i: usize) -> String {
    unsafe {
        let mut buf = [0u16; 600];
        let n = GetWindowTextW(hw(i), buf.as_mut_ptr(), 600);
        String::from_utf16_lossy(&buf[..n.max(0) as usize])
    }
}

// ───────────────────────── Час ─────────────────────────
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = (if y >= 0 { y } else { y - 399 }) / 400;
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

fn civil_from_days(z: i64) -> (i64, i64, i64) {
    let z = z + 719468;
    let era = (if z >= 0 { z } else { z - 146096 }) / 146097;
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (if m <= 2 { y + 1 } else { y }, m, d)
}

/// Локальний час у секундах (від 1970-01-01 00:00 за місцевим часом).
fn local_sec() -> i64 {
    unsafe {
        let mut t: SYSTEMTIME = std::mem::zeroed();
        GetLocalTime(&mut t);
        days_from_civil(t.wYear as i64, t.wMonth as i64, t.wDay as i64) * 86400
            + t.wHour as i64 * 3600
            + t.wMinute as i64 * 60
            + t.wSecond as i64
    }
}

fn fmt_hm(ts: i64) -> String {
    let s = ts.rem_euclid(86400);
    format!("{:02}:{:02}", s / 3600, s % 3600 / 60)
}

fn fmt_min(m: i64) -> String {
    let m = m.rem_euclid(1440);
    format!("{:02}:{:02}", m / 60, m % 60)
}

fn fmt_dur(sec: i64) -> String {
    let m = (sec / 60).max(0);
    if m >= 60 {
        format!("{} г {:02} хв", m / 60, m % 60)
    } else {
        format!("{} хв", m)
    }
}

// ───────────────────────── Стан і конфіг ─────────────────────────
type Days = Vec<(i64, Vec<(i64, i64)>)>; // (номер доби, [(від_хв, до_хв)])

#[derive(Default)]
struct State {
    address: String,
    interval: i64,
    warn: Vec<i64>,
    topmost: bool,
    last_ok: i64,
    queue: String,
    days: Days,
    fetching: bool,
    force: bool,
    retry: i64,
    msg: String,
    notified: Vec<(i64, i64)>,
}

thread_local! {
    static ST: RefCell<State> = RefCell::new(State::default());
}

fn cfg_path() -> std::path::PathBuf {
    let base = std::env::var("APPDATA").unwrap_or_else(|_| ".".into());
    let d = std::path::Path::new(&base).join("OutageWidget");
    let _ = std::fs::create_dir_all(&d);
    d.join("config.txt")
}

fn load_state() -> State {
    let mut s = State {
        interval: 30,
        warn: vec![15, 5],
        topmost: true,
        ..Default::default()
    };
    if let Ok(t) = std::fs::read_to_string(cfg_path()) {
        for line in t.lines() {
            if let Some((k, v)) = line.split_once('=') {
                match k {
                    "address" => s.address = v.to_string(),
                    "interval" => s.interval = v.parse().unwrap_or(30).clamp(5, 1440),
                    "warn" => s.warn = v.split(',').filter_map(|x| x.trim().parse().ok()).collect(),
                    "topmost" => s.topmost = v == "1",
                    "last_ok" => s.last_ok = v.parse().unwrap_or(0),
                    "queue" => s.queue = v.to_string(),
                    "day" => {
                        if let Some((d, list)) = v.split_once('|') {
                            let mut iv = vec![];
                            for p in list.split(',') {
                                if let Some((a, b)) = p.split_once('-') {
                                    if let (Ok(a), Ok(b)) = (a.parse(), b.parse()) {
                                        iv.push((a, b));
                                    }
                                }
                            }
                            if let Ok(d) = d.parse() {
                                s.days.push((d, iv));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    s
}

fn save_state(s: &State) {
    let mut o = format!(
        "address={}\ninterval={}\nwarn={}\ntopmost={}\nlast_ok={}\nqueue={}\n",
        s.address,
        s.interval,
        s.warn.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
        if s.topmost { 1 } else { 0 },
        s.last_ok,
        s.queue
    );
    for (d, iv) in &s.days {
        let l: Vec<String> = iv.iter().map(|(a, b)| format!("{}-{}", a, b)).collect();
        o += &format!("day={}|{}\n", d, l.join(","));
    }
    let _ = std::fs::write(cfg_path(), o);
}

/// Абсолютні інтервали (секунди), з'єднані на межі діб.
fn intervals(days: &Days) -> Vec<(i64, i64)> {
    let mut v: Vec<(i64, i64)> = vec![];
    for (d, list) in days {
        for (a, b) in list {
            v.push((d * 86400 + a * 60, d * 86400 + b * 60));
        }
    }
    v.sort();
    let mut m: Vec<(i64, i64)> = vec![];
    for (a, b) in v {
        match m.last_mut() {
            Some(l) if a <= l.1 => l.1 = l.1.max(b),
            _ => m.push((a, b)),
        }
    }
    m
}

// ───────────────────────── Мережа (WinHTTP) ─────────────────────────
struct Handle(*mut c_void);
impl Drop for Handle {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                WinHttpCloseHandle(self.0);
            }
        }
    }
}

fn http_post(ctype: &str, body: &[u8]) -> Result<String, String> {
    unsafe {
        let agent = w("OutageWidget/2.0");
        let ses = Handle(WinHttpOpen(
            agent.as_ptr(),
            WINHTTP_ACCESS_TYPE_DEFAULT_PROXY,
            null(),
            null(),
            0,
        ));
        if ses.0.is_null() {
            return Err("WinHttpOpen".into());
        }
        WinHttpSetTimeouts(ses.0, 10000, 10000, 15000, 15000);
        let host = w(HOST);
        let con = Handle(WinHttpConnect(ses.0, host.as_ptr(), 443, 0));
        if con.0.is_null() {
            return Err("немає з'єднання".into());
        }
        let verb = w("POST");
        let path = w(PATH);
        let req = Handle(WinHttpOpenRequest(
            con.0,
            verb.as_ptr(),
            path.as_ptr(),
            null(),
            null(),
            null(),
            WINHTTP_FLAG_SECURE,
        ));
        if req.0.is_null() {
            return Err("WinHttpOpenRequest".into());
        }
        let hdr = w(&format!(
            "Content-Type: {}\r\nAccept: application/json, text/plain, */*\r\nOrigin: https://svitlo.oe.if.ua\r\nReferer: https://svitlo.oe.if.ua/\r\n",
            ctype
        ));
        let ok = WinHttpSendRequest(
            req.0,
            hdr.as_ptr(),
            (hdr.len() - 1) as u32,
            body.as_ptr() as *const c_void,
            body.len() as u32,
            body.len() as u32,
            0,
        );
        if ok == 0 || WinHttpReceiveResponse(req.0, null_mut()) == 0 {
            return Err("немає відповіді від сервера (перевірте інтернет)".into());
        }
        let mut code: u32 = 0;
        let mut len: u32 = 4;
        WinHttpQueryHeaders(
            req.0,
            WINHTTP_QUERY_STATUS_CODE | WINHTTP_QUERY_FLAG_NUMBER,
            null(),
            &mut code as *mut u32 as *mut c_void,
            &mut len,
            null_mut(),
        );
        let mut out: Vec<u8> = vec![];
        loop {
            let mut avail: u32 = 0;
            if WinHttpQueryDataAvailable(req.0, &mut avail) == 0 || avail == 0 {
                break;
            }
            let mut buf = vec![0u8; avail as usize];
            let mut read: u32 = 0;
            if WinHttpReadData(req.0, buf.as_mut_ptr() as *mut c_void, avail, &mut read) == 0 {
                break;
            }
            out.extend_from_slice(&buf[..read as usize]);
            if out.len() > 2_000_000 {
                break;
            }
        }
        if code != 200 {
            return Err(format!("HTTP {}", code));
        }
        Ok(String::from_utf8_lossy(&out).into_owned())
    }
}

fn url_enc(s: &str) -> String {
    let mut o = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-_.~".contains(&b) {
            o.push(b as char);
        } else {
            o += &format!("%{:02X}", b);
        }
    }
    o
}

struct Parsed {
    queue: String,
    days: Days,
}

fn sval(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        _ => String::new(),
    }
}

fn hmin(s: &str) -> Option<i64> {
    let (h, m) = s.split_once(':')?;
    Some(h.trim().parse::<i64>().ok()? * 60 + m.trim().parse::<i64>().ok()?)
}

fn parse_resp(txt: &str) -> Result<Parsed, String> {
    let v: Value = serde_json::from_str(txt).map_err(|e| format!("некоректна відповідь: {}", e))?;
    let cur = &v["current"];
    let (a, b) = (sval(&cur["queue"]), sval(&cur["subQueue"]));
    if a.is_empty() || b.is_empty() {
        return Err("адресу не знайдено — перевірте формат".into());
    }
    let queue = format!("{}.{}", a, b);
    let sched = v["schedule"]
        .as_array()
        .ok_or_else(|| "у відповіді немає графіка".to_string())?;
    let mut days: Days = vec![];
    for day in sched {
        let ds = sval(&day["eventDate"]);
        let p: Vec<i64> = ds.split('.').filter_map(|x| x.parse().ok()).collect();
        if p.len() != 3 {
            continue;
        }
        let didx = days_from_civil(p[2], p[1], p[0]);
        let mut list: Vec<(i64, i64)> = vec![];
        if let Some(qs) = day["queues"].as_object() {
            let items: Vec<&Value> = match qs.get(&queue).and_then(|x| x.as_array()) {
                Some(arr) => arr.iter().collect(),
                None => qs.values().filter_map(|x| x.as_array()).flatten().collect(),
            };
            for it in items {
                let st = sval(&it["status"]);
                if !(st.is_empty() || st == "1") {
                    continue;
                }
                if let (Some(f), Some(t)) = (hmin(&sval(&it["from"])), hmin(&sval(&it["to"]))) {
                    list.push((f, if t <= f { t + 1440 } else { t }));
                }
            }
        }
        list.sort();
        days.push((didx, list));
    }
    Ok(Parsed { queue, days })
}

fn fetch(address: &str) -> Result<Parsed, String> {
    let body = format!(
        "accountNumber=&userSearchChoice=pob&address={}",
        url_enc(address)
    );
    let r1 = http_post("application/x-www-form-urlencoded", body.as_bytes())
        .and_then(|t| parse_resp(&t));
    if r1.is_ok() {
        return r1;
    }
    // запасний варіант: multipart/form-data
    let b = "----OutageWidgetBoundary7f3a";
    let mut mp = String::new();
    for (k, v) in [("accountNumber", ""), ("userSearchChoice", "pob"), ("address", address)] {
        mp += &format!("--{}\r\nContent-Disposition: form-data; name=\"{}\"\r\n\r\n{}\r\n", b, k, v);
    }
    mp += &format!("--{}--\r\n", b);
    http_post(&format!("multipart/form-data; boundary={}", b), mp.as_bytes())
        .and_then(|t| parse_resp(&t))
        .map_err(|e2| {
            // показуємо першу помилку, якщо вона інформативніша
            match &r1 {
                Err(e1) if !e1.starts_with("HTTP") => e1.clone(),
                _ => e2,
            }
        })
}

// ───────────────────────── Відображення ─────────────────────────
struct View {
    q: String,
    state: String,
    color: u32,
    next: String,
    day: String,
    upd: String,
    tip: String,
}

fn day_label(d: i64, today: i64) -> String {
    if d == today {
        "Сьогодні".into()
    } else if d == today + 1 {
        "Завтра".into()
    } else {
        let (_, m, dd) = civil_from_days(d);
        format!("{:02}.{:02}", dd, m)
    }
}

fn build_view(s: &State, iv: &[(i64, i64)], now: i64) -> View {
    let today = now.div_euclid(86400);
    let mut v = View {
        q: String::new(),
        state: String::new(),
        color: 0x888888,
        next: String::new(),
        day: String::new(),
        upd: String::new(),
        tip: String::new(),
    };
    if s.address.is_empty() {
        v.state = "Введіть адресу".into();
        v.next = "Вкажіть адресу і натисніть «Зберегти».".into();
    } else if s.queue.is_empty() {
        v.state = "Очікую дані…".into();
    } else {
        v.q = format!("Черга {} (за вашою адресою)", s.queue);
        let cur = iv.iter().find(|(a, b)| *a <= now && now < *b);
        let nxt = iv.iter().find(|(a, _)| *a > now);
        let mut txt = String::new();
        if let Some((_, e)) = cur {
            v.state = "Світла немає".into();
            v.color = 0x2B39C0;
            txt = format!("Увімкнуть орієнтовно о {} (через {}).", fmt_hm(*e), fmt_dur(e - now));
        } else {
            v.state = "Світло є".into();
            v.color = 0x3D8B2E;
        }
        if let Some((a, b)) = nxt {
            let d = a.div_euclid(86400);
            let when = if d == today {
                String::new()
            } else {
                format!("{} ", day_label(d, today).to_lowercase())
            };
            if !txt.is_empty() {
                txt.push('\n');
            }
            txt += &format!(
                "Наступне відключення: {}{}–{} (через {}).",
                when,
                fmt_hm(*a),
                fmt_hm(*b),
                fmt_dur(a - now)
            );
        } else if cur.is_none() {
            txt = "Відключень у наявному графіку більше немає.".into();
        }
        v.next = txt;
        let mut days: Vec<&(i64, Vec<(i64, i64)>)> = s.days.iter().filter(|d| d.0 >= today).collect();
        days.sort_by_key(|d| d.0);
        let mut lines: Vec<String> = vec![];
        if !s.days.iter().any(|d| d.0 == today) {
            lines.push("Дані на сьогодні ще не отримано.".into());
        }
        for (d, l) in days {
            let t = if l.is_empty() {
                "відключень немає".to_string()
            } else {
                l.iter()
                    .map(|(a, b)| format!("{}–{}", fmt_min(*a), fmt_min(*b)))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            lines.push(format!("{}: {}", day_label(*d, today), t));
        }
        v.day = lines.join("\r\n");
    }
    v.tip = format!("{} {}", v.state, v.next.replace('\n', " ")).trim().to_string();
    let due = s.last_ok + s.interval * 60;
    v.upd = if s.fetching {
        "Оновлення…".into()
    } else {
        format!(
            "Оновлено: {} • наступне: {} (мережа з {})",
            if s.last_ok > 0 { fmt_hm(s.last_ok) } else { "—".into() },
            fmt_hm(due),
            fmt_hm(due - PRE)
        )
    };
    if !s.msg.is_empty() {
        v.upd += &format!("\r\n{}", s.msg);
    }
    v
}

fn notify(text: String) {
    std::thread::spawn(move || unsafe {
        MessageBoxW(
            null_mut(),
            w(&text).as_ptr(),
            w("Відключення світла").as_ptr(),
            MB_OK | MB_ICONWARNING | MB_TOPMOST | MB_SETFOREGROUND,
        );
    });
}

// ───────────────────────── Іконка в треї ─────────────────────────
const ICN: AtomicIsize = AtomicIsize::new(0);
static ICONS: [AtomicIsize; 3] = [ICN; 3];
thread_local! {
    static TRAY_LAST: RefCell<(u32, String)> = RefCell::new((0, String::new()));
}

unsafe fn make_icon(color: u32) -> HICON {
    let (r, g, b) = ((color & 0xFF) as u8, ((color >> 8) & 0xFF) as u8, ((color >> 16) & 0xFF) as u8);
    let mut px = [0u8; 16 * 16 * 4];
    for y in 0..16 {
        for x in 0..16 {
            let (dx, dy) = (x as f32 - 7.5, y as f32 - 7.5);
            if dx * dx + dy * dy <= 7.4 * 7.4 {
                let i = (y * 16 + x) * 4;
                px[i] = b;
                px[i + 1] = g;
                px[i + 2] = r;
                px[i + 3] = 255;
            }
        }
    }
    let mask = [0u8; 32];
    let color_bmp = CreateBitmap(16, 16, 1, 32, px.as_ptr() as *const c_void);
    let mask_bmp = CreateBitmap(16, 16, 1, 1, mask.as_ptr() as *const c_void);
    let info = ICONINFO { fIcon: 1, xHotspot: 0, yHotspot: 0, hbmMask: mask_bmp, hbmColor: color_bmp };
    let icon = CreateIconIndirect(&info);
    DeleteObject(color_bmp as HGDIOBJ);
    DeleteObject(mask_bmp as HGDIOBJ);
    icon
}

unsafe fn icon_for(color: u32) -> HICON {
    let slot = match color {
        0x2B39C0 => 0,
        0x3D8B2E => 1,
        _ => 2,
    };
    let mut h = ICONS[slot].load(Relaxed) as HICON;
    if h.is_null() {
        h = make_icon(match slot {
            0 => 0x2B39C0,
            1 => 0x3D8B2E,
            _ => 0x888888,
        });
        if h.is_null() {
            // запасний варіант: стандартна системна іконка
            return LoadIconW(null_mut(), IDI_APPLICATION);
        }
        ICONS[slot].store(h as isize, Relaxed);
    }
    h
}

unsafe fn tray_notify(hwnd: HWND, msg: u32, color: u32, tip: &str) -> bool {
    let mut nid: NOTIFYICONDATAW = std::mem::zeroed();
    nid.cbSize = std::mem::size_of::<NOTIFYICONDATAW>() as u32;
    nid.hWnd = hwnd;
    nid.uID = 1;
    nid.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP;
    nid.uCallbackMessage = WM_TRAY;
    nid.hIcon = icon_for(color);
    for (i, c) in tip.encode_utf16().take(120).enumerate() {
        nid.szTip[i] = c;
    }
    let ok = Shell_NotifyIconW(msg, &nid) != 0;
    if !ok {
        TRAY_ERR.store(GetLastError(), Relaxed);
    }
    ok
}

fn tray_update(hwnd: HWND, color: u32, tip: &str) {
    let changed = TRAY_LAST.with(|t| {
        let mut t = t.borrow_mut();
        let ch = t.0 != color || t.1 != tip;
        if ch {
            *t = (color, tip.to_string());
        }
        ch
    });
    unsafe {
        if !TRAY_OK.load(Relaxed) {
            // (пере)додаємо іконку: перший запуск, перезапуск провідника або попередня помилка
            if tray_notify(hwnd, NIM_ADD, color, tip) {
                TRAY_OK.store(true, Relaxed);
            }
        } else if changed && !tray_notify(hwnd, NIM_MODIFY, color, tip) {
            TRAY_OK.store(false, Relaxed);
        }
    }
}

unsafe fn show_window(hwnd: HWND) {
    ShowWindow(hwnd, SW_SHOW);
    ShowWindow(hwnd, SW_RESTORE);
    SetForegroundWindow(hwnd);
}

unsafe fn tray_menu(hwnd: HWND) {
    let m = CreatePopupMenu();
    AppendMenuW(m, MF_STRING, 1, w("Відкрити").as_ptr());
    AppendMenuW(m, MF_STRING, 2, w("Вийти").as_ptr());
    let mut pt = POINT { x: 0, y: 0 };
    GetCursorPos(&mut pt);
    SetForegroundWindow(hwnd);
    let cmd = TrackPopupMenu(m, TPM_RIGHTBUTTON | TPM_RETURNCMD, pt.x, pt.y, 0, hwnd, null());
    DestroyMenu(m);
    match cmd {
        1 => show_window(hwnd),
        2 => {
            DestroyWindow(hwnd);
        }
        _ => {}
    }
}

// ───────────────────────── Логіка таймера ─────────────────────────
fn tick(hwnd: HWND) {
    let now = local_sec();
    let mut to_fetch: Option<String> = None;
    let mut notes: Vec<String> = vec![];
    let (view, delay) = ST.with(|c| {
        let mut s = c.borrow_mut();
        let iv = intervals(&s.days);
        let due = s.last_ok + s.interval * 60;
        let win = std::cmp::max(due - PRE, s.retry);
        if !s.address.is_empty() && !s.fetching && (s.force || now >= win) {
            s.fetching = true;
            s.force = false;
            to_fetch = Some(s.address.clone());
        }
        let warn = s.warn.clone();
        for &(st, _) in &iv {
            for &wm in &warn {
                if st - wm * 60 <= now && now < st && !s.notified.contains(&(st, wm)) {
                    s.notified.push((st, wm));
                    notes.push(format!(
                        "Черга {}: відключення о {} (через {})",
                        s.queue,
                        fmt_hm(st),
                        fmt_dur(st - now)
                    ));
                }
            }
        }
        let view = build_view(&s, &iv, now);
        let mut d: i64 = 60;
        {
            let mut consider = |t: i64| {
                if t > now && t - now < d {
                    d = t - now;
                }
            };
            if !s.address.is_empty() && !s.fetching {
                consider(win);
            }
            for &(a, b) in &iv {
                consider(a);
                consider(b);
                for &wm in &warn {
                    consider(a - wm * 60);
                }
            }
        }
        (view, d)
    });

    tray_update(hwnd, view.color, &view.tip);
    unsafe {
        InvalidateRect(hwnd, null(), 0);
    }

    if let Some(addr) = to_fetch {
        let h = hwnd as isize;
        std::thread::spawn(move || {
            let r = fetch(&addr);
            let b = Box::into_raw(Box::new(r));
            unsafe {
                PostMessageW(h as HWND, WM_FETCHED, 0, b as isize);
            }
        });
    }
    for n in notes {
        notify(n);
    }
    unsafe {
        SetTimer(hwnd, TIMER_ID, (delay.max(1) * 1000 + 300) as u32, None);
    }
}

fn apply(hwnd: HWND) {
    let addr = get_text(A_ADDR)
        .split(',')
        .map(|x| x.trim())
        .collect::<Vec<_>>()
        .join(",");
    let interval = get_text(A_INT).trim().parse::<i64>().ok().map(|x| x.clamp(5, 1440));
    let mut warn: Vec<i64> = get_text(A_WARN)
        .split(',')
        .filter_map(|x| x.trim().parse().ok())
        .collect();
    warn.sort_by(|a, b| b.cmp(a));
    warn.dedup();
    let top = UI.with(|u| u.borrow().top);
    ST.with(|c| {
        let mut s = c.borrow_mut();
        if addr != s.address {
            s.address = addr;
            s.days.clear();
            s.queue.clear();
            s.last_ok = 0;
            s.retry = 0;
            s.msg.clear();
            s.notified.clear();
        }
        if let Some(i) = interval {
            s.interval = i;
        }
        s.warn = warn;
        s.topmost = top;
        save_state(&s);
    });
    unsafe {
        SetWindowPos(
            hwnd,
            if top { HWND_TOPMOST } else { HWND_NOTOPMOST },
            0,
            0,
            0,
            0,
            SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE,
        );
    }
}

fn on_fetched(lparam: LPARAM) {
    let r = unsafe { *Box::from_raw(lparam as *mut Result<Parsed, String>) };
    let now = local_sec();
    let mut ok = false;
    ST.with(|c| {
        let mut s = c.borrow_mut();
        let due = s.last_ok + s.interval * 60;
        s.fetching = false;
        match r {
            Ok(p) => {
                s.queue = p.queue;
                s.days = p.days;
                s.last_ok = now;
                s.retry = 0;
                s.msg.clear();
                ok = true;
            }
            Err(e) => {
                s.msg = format!("Помилка оновлення: {}", e);
                s.retry = now + if now < due { 60 } else { 300 };
            }
        }
        save_state(&s);
    });
    if ok {
        UI.with(|u| u.borrow_mut().seg_t0 = unsafe { GetTickCount64() });
    }
}

// ───────────────────────── Малювання (GDI, подвійна буферизація) ─────────────────────────
const fn rgb(r: u32, g: u32, b: u32) -> u32 {
    r | (g << 8) | (b << 16)
}
const BG: u32 = rgb(0x12, 0x15, 0x1A);
const CARD: u32 = rgb(0x1C, 0x21, 0x29);
const TRACK: u32 = rgb(0x2A, 0x31, 0x3B);
const INPUT: u32 = rgb(0x26, 0x2D, 0x38);
const TEXT: u32 = rgb(0xF2, 0xF4, 0xF7);
const MUTED: u32 = rgb(0x8B, 0x95, 0xA3);
const GREEN: u32 = rgb(0x34, 0xC7, 0x59);
const RED: u32 = rgb(0xF0, 0x56, 0x4D);
const GRAY: u32 = rgb(0x6B, 0x75, 0x83);
const BLUE: u32 = rgb(0x3B, 0x82, 0xF6);
const BLUE_HI: u32 = rgb(0x5B, 0x9B, 0xFF);

fn lerp_c(a: u32, b: u32, t: f32) -> u32 {
    let t = t.clamp(0.0, 1.0);
    let ch = |s: u32| -> u32 {
        let x = ((a >> s) & 0xFF) as f32;
        let y = ((b >> s) & 0xFF) as f32;
        ((x + (y - x) * t).round() as u32) & 0xFF
    };
    ch(0) | (ch(8) << 8) | (ch(16) << 16)
}

#[derive(Clone, Copy)]
struct Ui {
    screen: i32, // 0 — головний, 1 — налаштування
    hover: i32,  // 1 оновити, 2 шестерня/назад, 3 перемикач, 4 зберегти
    hv: [f32; 5],
    top: bool,
    tog: f32,
    prog: f32,
    seg_t0: u64,
    last: u64,
}

thread_local! {
    static UI: RefCell<Ui> = RefCell::new(Ui {
        screen: 0, hover: 0, hv: [0.0; 5], top: true, tog: 1.0, prog: 0.0, seg_t0: 0, last: 0,
    });
}

struct DayRow {
    label: String,
    total: String,
    text: String,
    bars: Vec<(f32, f32)>,
}

struct Model {
    mode: u8, // 0 немає адреси, 1 чекаю дані, 2 світло є, 3 світла немає
    queue: String,
    headline: String,
    sub: String,
    detail: String,
    prog: Option<(f32, String, String)>,
    days: Vec<DayRow>,
    now_frac: f32,
    footer: String,
    err: String,
    fetching: bool,
}

fn model(s: &State, now: i64) -> Model {
    let iv = intervals(&s.days);
    let today = now.div_euclid(86400);
    let mut m = Model {
        mode: 0,
        queue: s.queue.clone(),
        headline: String::new(),
        sub: String::new(),
        detail: String::new(),
        prog: None,
        days: vec![],
        now_frac: (now - today * 86400) as f32 / 86400.0,
        footer: String::new(),
        err: String::new(),
        fetching: s.fetching,
    };
    if s.address.is_empty() {
        m.headline = "Потрібна адреса".into();
        m.sub = "Відкрийте налаштування (⚙) і вкажіть адресу.".into();
    } else if s.queue.is_empty() {
        m.mode = 1;
        m.headline = "Очікую дані…".into();
        m.sub = if s.fetching { "Отримую графік…".into() } else { String::new() };
    } else {
        let cur = iv.iter().find(|(a, b)| *a <= now && now < *b).copied();
        let nxt = iv.iter().find(|(a, _)| *a > now).copied();
        if let Some((cs, ce)) = cur {
            m.mode = 3;
            m.headline = "Світла немає".into();
            m.sub = format!("Увімкнуть о {} · через {}", fmt_hm(ce), fmt_dur(ce - now));
            m.detail = format!("Це відключення: {}–{}", fmt_hm(cs), fmt_hm(ce));
            m.prog = Some((
                (now - cs) as f32 / (ce - cs).max(1) as f32,
                format!("з {}", fmt_hm(cs)),
                format!("ввімкнення о {}", fmt_hm(ce)),
            ));
        } else {
            m.mode = 2;
            m.headline = "Світло є".into();
            if let Some((ns, ne)) = nxt {
                let d = ns.div_euclid(86400);
                let when = if d == today { String::new() } else { format!("{} ", day_label(d, today).to_lowercase()) };
                m.sub = format!("Відключення через {}", fmt_dur(ns - now));
                m.detail = format!("Наступне: {}{}–{}", when, fmt_hm(ns), fmt_hm(ne));
                let day0 = today * 86400;
                let from = iv.iter().filter(|x| x.1 <= now).map(|x| x.1).max().unwrap_or(day0).max(day0);
                m.prog = Some((
                    (now - from) as f32 / (ns - from).max(1) as f32,
                    format!("з {}", fmt_hm(from)),
                    format!("відключення о {}", fmt_hm(ns)),
                ));
            } else {
                m.sub = "Відключень у графіку більше немає".into();
            }
        }
        for off in 0..2 {
            let d = today + off;
            let (_, mo, dd) = civil_from_days(d);
            let label = format!("{} · {:02}.{:02}", if off == 0 { "Сьогодні" } else { "Завтра" }, dd, mo);
            let mut row = DayRow { label, total: String::new(), text: "дані ще не опубліковано".into(), bars: vec![] };
            if let Some((_, list)) = s.days.iter().find(|x| x.0 == d) {
                let mut sum = 0;
                for &(a, b) in list {
                    let b = b.min(1440);
                    row.bars.push((a as f32 / 1440.0, b as f32 / 1440.0));
                    sum += (b - a).max(0);
                }
                if list.is_empty() {
                    row.text = "відключень немає".into();
                } else {
                    row.text = list
                        .iter()
                        .map(|(a, b)| format!("{}–{}", fmt_min(*a), fmt_min(*b)))
                        .collect::<Vec<_>>()
                        .join("  ·  ");
                    row.total = format!("разом {}", fmt_dur(sum * 60));
                }
            }
            m.days.push(row);
        }
    }
    let due = s.last_ok + s.interval * 60;
    m.footer = if s.fetching {
        "Оновлення…".into()
    } else if s.last_ok > 0 {
        format!("Оновлено {} · наступне {} (мережа з {})", fmt_hm(s.last_ok), fmt_hm(due), fmt_hm(due - PRE))
    } else {
        "Ще не оновлювалось".into()
    };
    m.err = s.msg.clone();
    if !TRAY_OK.load(Relaxed) {
        if !m.err.is_empty() {
            m.err.push_str("  ");
        }
        m.err += &format!("Трей: помилка {}", TRAY_ERR.load(Relaxed));
    }
    m
}

unsafe fn rr(dc: HDC, x: i32, y: i32, wd: i32, ht: i32, r: i32, col: u32) {
    let b = CreateSolidBrush(col);
    let ob = SelectObject(dc, b as HGDIOBJ);
    let op = SelectObject(dc, GetStockObject(NULL_PEN));
    RoundRect(dc, x, y, x + wd + 1, y + ht + 1, r * 2, r * 2);
    SelectObject(dc, op);
    SelectObject(dc, ob);
    DeleteObject(b as HGDIOBJ);
}

unsafe fn rr_line(dc: HDC, x: i32, y: i32, wd: i32, ht: i32, r: i32, col: u32, pw: i32) {
    let p = CreatePen(PS_SOLID, pw, col);
    let op = SelectObject(dc, p as HGDIOBJ);
    let ob = SelectObject(dc, GetStockObject(NULL_BRUSH));
    RoundRect(dc, x, y, x + wd + 1, y + ht + 1, r * 2, r * 2);
    SelectObject(dc, ob);
    SelectObject(dc, op);
    DeleteObject(p as HGDIOBJ);
}

unsafe fn disc(dc: HDC, cx: i32, cy: i32, r: i32, col: u32) {
    let b = CreateSolidBrush(col);
    let ob = SelectObject(dc, b as HGDIOBJ);
    let op = SelectObject(dc, GetStockObject(NULL_PEN));
    Ellipse(dc, cx - r, cy - r, cx + r + 1, cy + r + 1);
    SelectObject(dc, op);
    SelectObject(dc, ob);
    DeleteObject(b as HGDIOBJ);
}

unsafe fn ring(dc: HDC, cx: i32, cy: i32, r: i32, col: u32, pw: i32) {
    let p = CreatePen(PS_SOLID, pw, col);
    let op = SelectObject(dc, p as HGDIOBJ);
    let ob = SelectObject(dc, GetStockObject(NULL_BRUSH));
    Ellipse(dc, cx - r, cy - r, cx + r + 1, cy + r + 1);
    SelectObject(dc, ob);
    SelectObject(dc, op);
    DeleteObject(p as HGDIOBJ);
}

unsafe fn txt(dc: HDC, s: &str, x: i32, y: i32, wd: i32, ht: i32, f: usize, col: u32, fl: u32) {
    let mut r = RECT { left: x, top: y, right: x + wd, bottom: y + ht };
    let old = SelectObject(dc, FONTS[f].load(Relaxed) as HGDIOBJ);
    SetTextColor(dc, col);
    let ws = w(s);
    DrawTextW(dc, ws.as_ptr(), -1, &mut r, fl | DT_NOPREFIX | DT_SINGLELINE | DT_END_ELLIPSIS);
    SelectObject(dc, old);
}

const L: u32 = DT_LEFT;
const R: u32 = DT_RIGHT;
const C: u32 = DT_CENTER | DT_VCENTER;
const LV: u32 = DT_LEFT | DT_VCENTER;

unsafe fn icon_btn(dc: HDC, x: i32, y: i32, glyph: &str, hv: f32) {
    rr(dc, x, y, 36, 36, 18, lerp_c(BG, TRACK, hv));
    txt(dc, glyph, x, y, 36, 36, F_ICON, lerp_c(MUTED, TEXT, hv), C);
}

unsafe fn spinner(dc: HDC, cx: i32, cy: i32, ms: u64) {
    let head = ((ms / 90) % 8) as i32;
    for i in 0..8 {
        let a = i as f32 * std::f32::consts::PI / 4.0;
        let age = ((head - i).rem_euclid(8)) as f32 / 8.0;
        let x = cx + (a.cos() * 9.0).round() as i32;
        let y = cy + (a.sin() * 9.0).round() as i32;
        disc(dc, x, y, 2, lerp_c(TEXT, BG, age));
    }
}

fn inr(x: i32, y: i32, rx: i32, ry: i32, rw: i32, rh: i32) -> bool {
    x >= rx && x < rx + rw && y >= ry && y < ry + rh
}

fn hit(x: i32, y: i32, screen: i32) -> i32 {
    if screen == 0 {
        if inr(x, y, 332, 8, 40, 40) {
            1
        } else if inr(x, y, 374, 8, 40, 40) {
            2
        } else {
            0
        }
    } else if inr(x, y, 374, 8, 40, 40) {
        2
    } else if inr(x, y, 20, 346, 380, 36) {
        3
    } else if inr(x, y, 20, 400, 380, 44) {
        4
    } else {
        0
    }
}

/// Крок анімації: наведення, перемикач, плавний прогрес. Викликається з малювання.
unsafe fn step(hwnd: HWND, u: &mut Ui, prog_target: f32, ms: u64) {
    let dt = (ms.saturating_sub(u.last)).min(200) as f32;
    u.last = ms;
    let k = |rate: f32| (dt / rate).min(1.0);
    let mut pt = POINT { x: 0, y: 0 };
    GetCursorPos(&mut pt);
    let over = WindowFromPoint(pt) == hwnd;
    ScreenToClient(hwnd, &mut pt);
    u.hover = if over { hit(pt.x, pt.y, u.screen) } else { 0 };
    for i in 1..5 {
        let t = if u.hover == i as i32 { 1.0 } else { 0.0 };
        u.hv[i] += (t - u.hv[i]) * k(110.0);
    }
    u.tog += ((if u.top { 1.0 } else { 0.0 }) - u.tog) * k(100.0);
    u.prog += (prog_target - u.prog) * k(350.0);
}

unsafe fn draw_header(dc: HDC, u: &Ui, m: &Model, ms: u64) {
    if u.screen == 0 {
        txt(dc, "Світло", 20, 10, 100, 36, F_TITLE, TEXT, LV);
        if !m.queue.is_empty() {
            rr(dc, 98, 16, 92, 24, 12, TRACK);
            txt(dc, &format!("Черга {}", m.queue), 98, 16, 92, 24, F_SM, TEXT, C);
        }
        if m.fetching {
            spinner(dc, 352, 28, ms);
        } else {
            icon_btn(dc, 334, 10, "\u{E72C}", u.hv[1]);
        }
        icon_btn(dc, 376, 10, "\u{E713}", u.hv[2]);
    } else {
        txt(dc, "Налаштування", 20, 10, 250, 36, F_TITLE, TEXT, LV);
        icon_btn(dc, 376, 10, "\u{E72B}", u.hv[2]);
    }
}

unsafe fn draw_status(dc: HDC, u: &Ui, m: &Model, ms: u64) {
    rr(dc, 20, 64, 380, 160, 16, CARD);
    let accent = match m.mode {
        2 => GREEN,
        3 => RED,
        _ => GRAY,
    };
    let (cx, cy) = (72, 116);
    // «пульс»: два кільця, що розходяться
    for off in [0.0f32, 0.5] {
        let p = ((ms % 2400) as f32 / 2400.0 + off) % 1.0;
        ring(dc, cx, cy, 31 + (p * 17.0) as i32, lerp_c(accent, CARD, p.powf(0.6)), 2);
    }
    disc(dc, cx, cy, 30, accent);
    let glyph = match m.mode {
        2 => "\u{2713}",
        3 => "\u{2715}",
        _ => "\u{2026}",
    };
    txt(dc, glyph, cx - 30, cy - 30, 60, 60, F_SYM, rgb(255, 255, 255), C);
    txt(dc, &m.headline, 124, 80, 270, 36, F_LG, if m.mode >= 2 { accent } else { TEXT }, LV);
    txt(dc, &m.sub, 124, 118, 270, 22, F_MD, TEXT, LV);
    txt(dc, &m.detail, 124, 142, 270, 20, F_SM, MUTED, LV);
    if let Some((_, l, r)) = &m.prog {
        let (bx, by, bw) = (36, 190, 348);
        rr(dc, bx, by, bw, 8, 4, TRACK);
        let fw = ((bw as f32) * u.prog.clamp(0.0, 1.0)) as i32;
        if fw > 0 {
            rr(dc, bx, by, fw.max(8), 8, 4, accent);
        }
        txt(dc, l, bx, by + 12, 170, 18, F_SM, MUTED, L);
        txt(dc, r, bx + 178, by + 12, 170, 18, F_SM, MUTED, R);
    }
}

unsafe fn draw_timeline(dc: HDC, u: &Ui, m: &Model, ms: u64) {
    rr(dc, 20, 236, 380, 208, 16, CARD);
    txt(dc, "ГРАФІК ВІДКЛЮЧЕНЬ", 36, 246, 250, 18, F_SM, MUTED, L);
    let t = (ms.saturating_sub(u.seg_t0) as f32 / 800.0).clamp(0.0, 1.0);
    let e = 1.0 - (1.0 - t).powi(3);
    let (bx, bw) = (36, 348);
    for (i, row) in m.days.iter().enumerate() {
        let y0 = 268 + i as i32 * 88;
        txt(dc, &row.label, bx, y0, 200, 20, F_MDB, TEXT, LV);
        txt(dc, &row.total, bx + 150, y0, 198, 20, F_SM, MUTED, R | DT_VCENTER);
        let by = y0 + 26;
        rr(dc, bx, by, bw, 18, 6, TRACK);
        for &(a, b) in &row.bars {
            let x1 = bx + (a * bw as f32) as i32;
            let w1 = (((b - a) * bw as f32) * e) as i32;
            if w1 > 0 {
                rr(dc, x1, by, w1.max(4), 18, 5, RED);
            }
        }
        if i == 0 {
            for h in [0, 6, 12, 18, 24] {
                let x = bx + h * bw / 24;
                txt(dc, &h.to_string(), x - 15, by + 20, 30, 14, F_SM, GRAY, C);
            }
            let nx = bx + (m.now_frac * bw as f32) as i32;
            rr(dc, nx - 1, by - 5, 3, 28, 1, TEXT);
            disc(dc, nx, by - 5, 3, TEXT);
        }
        let ty = if i == 0 { by + 36 } else { by + 22 };
        txt(dc, &row.text, bx, ty, bw, 20, F_SM, MUTED, LV);
    }
}

unsafe fn input_box(dc: HDC, x: i32, y: i32, wd: i32, edit: usize) {
    rr(dc, x, y, wd, 34, 8, INPUT);
    let focused = GetFocus() == hw(edit);
    rr_line(dc, x, y, wd, 34, 8, if focused { BLUE } else { TRACK }, if focused { 2 } else { 1 });
}

unsafe fn draw_settings(dc: HDC, u: &Ui) {
    txt(dc, "Адреса", 20, 76, 300, 20, F_MDB, TEXT, LV);
    input_box(dc, 20, 100, 380, A_ADDR);
    txt(dc, "Формат: Івано-Франківськ,Вулиця,№", 20, 138, 380, 18, F_SM, MUTED, LV);
    txt(dc, "Оновлювати кожні (хв)", 20, 174, 300, 20, F_MDB, TEXT, LV);
    input_box(dc, 20, 198, 100, A_INT);
    txt(dc, "Попереджати за (хв), через кому", 20, 272, 380, 20, F_MDB, TEXT, LV);
    input_box(dc, 20, 296, 220, A_WARN);
    txt(dc, "Поверх інших вікон", 20, 350, 300, 28, F_MD, lerp_c(TEXT, rgb(255, 255, 255), u.hv[3]), LV);
    rr(dc, 346, 352, 48, 24, 12, lerp_c(TRACK, BLUE, u.tog));
    disc(dc, 358 + (u.tog * 24.0) as i32, 364, 9, rgb(255, 255, 255));
    rr(dc, 20, 400, 380, 44, 12, lerp_c(BLUE, BLUE_HI, u.hv[4]));
    txt(dc, "Зберегти", 20, 400, 380, 44, F_MDB, rgb(255, 255, 255), C);
    txt(dc, "Мережа використовується лише в момент оновлення.", 20, 458, 380, 18, F_SM, MUTED, LV);
}

unsafe fn draw(hwnd: HWND, dc: HDC) {
    let now = local_sec();
    let ms = GetTickCount64();
    let m = ST.with(|c| model(&c.borrow(), now));
    let target = m.prog.as_ref().map(|p| p.0.clamp(0.0, 1.0)).unwrap_or(0.0);
    let u: Ui = UI.with(|c| {
        let mut u = c.borrow_mut();
        step(hwnd, &mut u, target, ms);
        *u
    });
    let bg = CreateSolidBrush(BG);
    let rc = RECT { left: 0, top: 0, right: CW, bottom: CH };
    FillRect(dc, &rc, bg);
    DeleteObject(bg as HGDIOBJ);
    SetBkMode(dc, 1);
    draw_header(dc, &u, &m, ms);
    if u.screen == 0 {
        draw_status(dc, &u, &m, ms);
        draw_timeline(dc, &u, &m, ms);
        txt(dc, &m.footer, 20, 454, 380, 18, F_SM, MUTED, LV);
        txt(dc, &m.err, 20, 474, 380, 18, F_SM, RED, LV);
    } else {
        draw_settings(dc, &u);
    }
}

unsafe fn paint(hwnd: HWND) {
    let mut ps: PAINTSTRUCT = std::mem::zeroed();
    let hdc = BeginPaint(hwnd, &mut ps);
    let mdc = CreateCompatibleDC(hdc);
    let bmp = CreateCompatibleBitmap(hdc, CW, CH);
    let old = SelectObject(mdc, bmp as HGDIOBJ);
    draw(hwnd, mdc);
    BitBlt(hdc, 0, 0, CW, CH, mdc, 0, 0, SRCCOPY);
    SelectObject(mdc, old);
    DeleteObject(bmp as HGDIOBJ);
    DeleteDC(mdc);
    EndPaint(hwnd, &ps);
}

// ───────────────────────── Вікно ─────────────────────────
unsafe fn make_font(face: &str, h: i32, weight: i32) -> HFONT {
    CreateFontW(h, 0, 0, 0, weight, 0, 0, 0, 1, 0, 0, 5, 0, w(face).as_ptr())
}

unsafe fn make_edit(parent: HWND, text: &str, r: (i32, i32, i32, i32), extra: u32, font: HFONT) -> HWND {
    let h = CreateWindowExW(
        0,
        w("EDIT").as_ptr(),
        w(text).as_ptr(),
        WS_CHILD | WS_TABSTOP | ES_AUTOHSCROLL as u32 | extra,
        r.0,
        r.1,
        r.2,
        r.3,
        parent,
        null_mut(),
        GetModuleHandleW(null()),
        null(),
    );
    SendMessageW(h, WM_SETFONT, font as usize, 1);
    h
}

unsafe fn anim_start(hwnd: HWND) {
    SetTimer(hwnd, ANIM_ID, 40, None);
}

unsafe fn anim_stop(hwnd: HWND) {
    KillTimer(hwnd, ANIM_ID);
}

unsafe fn set_screen(hwnd: HWND, s: i32) {
    let top = ST.with(|c| c.borrow().topmost);
    UI.with(|u| {
        let mut u = u.borrow_mut();
        u.screen = s;
        if s == 1 {
            u.top = top;
        } else {
            u.seg_t0 = GetTickCount64();
        }
    });
    for i in 0..3 {
        ShowWindow(hw(i), if s == 1 { SW_SHOW } else { SW_HIDE });
    }
    if s == 1 {
        SetFocus(hw(A_ADDR));
    }
    InvalidateRect(hwnd, null(), 0);
}

unsafe fn on_create(hwnd: HWND) {
    let (addr, interval, warn, top) = ST.with(|c| {
        let s = c.borrow();
        (
            s.address.clone(),
            s.interval.to_string(),
            s.warn.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
            s.topmost,
        )
    });
    let fonts = [
        make_font("Segoe UI", -13, 400),
        make_font("Segoe UI", -15, 400),
        make_font("Segoe UI", -15, 600),
        make_font("Segoe UI", -26, 700),
        make_font("Segoe UI", -20, 700),
        make_font("Segoe MDL2 Assets", -18, 400),
        make_font("Segoe UI Symbol", -30, 700),
    ];
    for (i, f) in fonts.iter().enumerate() {
        FONTS[i].store(*f as isize, Relaxed);
    }
    INPUT_BRUSH.store(CreateSolidBrush(INPUT) as isize, Relaxed);
    let inp = make_font("Segoe UI", -16, 400);
    HW[A_ADDR].store(make_edit(hwnd, &addr, (32, 106, 356, 22), 0, inp) as isize, Relaxed);
    HW[A_INT].store(make_edit(hwnd, &interval, (32, 204, 76, 22), ES_NUMBER as u32, inp) as isize, Relaxed);
    HW[A_WARN].store(make_edit(hwnd, &warn, (32, 302, 196, 22), 0, inp) as isize, Relaxed);
    UI.with(|u| {
        let mut u = u.borrow_mut();
        u.top = top;
        u.tog = if top { 1.0 } else { 0.0 };
        u.seg_t0 = GetTickCount64();
    });
    SetWindowPos(
        hwnd,
        if top { HWND_TOPMOST } else { HWND_NOTOPMOST },
        0,
        0,
        0,
        0,
        SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE,
    );
}

unsafe extern "system" fn wndproc(hwnd: HWND, msg: u32, wp: WPARAM, lp: LPARAM) -> LRESULT {
    if msg != 0 && msg == TASKBAR_MSG.load(Relaxed) {
        TRAY_OK.store(false, Relaxed); // провідник перезапустився — додамо іконку знову
        tick(hwnd);
        return 0;
    }
    match msg {
        WM_CREATE => {
            on_create(hwnd);
            tray_update(hwnd, 0x888888, "Світло");
            tick(hwnd);
            0
        }
        WM_PAINT => {
            paint(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_SHOWWINDOW => {
            if wp != 0 {
                UI.with(|u| u.borrow_mut().seg_t0 = GetTickCount64());
                anim_start(hwnd);
            } else {
                anim_stop(hwnd);
            }
            DefWindowProcW(hwnd, msg, wp, lp)
        }
        WM_SIZE => {
            if wp == SIZE_MINIMIZED as usize {
                anim_stop(hwnd);
            } else if wp == SIZE_RESTORED as usize && IsWindowVisible(hwnd) != 0 {
                anim_start(hwnd);
            }
            DefWindowProcW(hwnd, msg, wp, lp)
        }
        WM_CLOSE => {
            if TRAY_OK.load(Relaxed) {
                ShowWindow(hwnd, SW_HIDE); // у трей; програма працює далі
            } else {
                ShowWindow(hwnd, SW_MINIMIZE); // без трею не ховаємо, щоб вікно не загубилось
            }
            0
        }
        WM_TRAY => {
            match (lp & 0xFFFF) as u32 {
                WM_LBUTTONUP => show_window(hwnd),
                WM_RBUTTONUP => tray_menu(hwnd),
                _ => {}
            }
            0
        }
        WM_TIMER => {
            if wp == ANIM_ID {
                InvalidateRect(hwnd, null(), 0);
            } else {
                tick(hwnd);
            }
            0
        }
        WM_FETCHED => {
            on_fetched(lp);
            tick(hwnd);
            0
        }
        WM_SETCURSOR => {
            let over = UI.with(|u| u.borrow().hover) > 0;
            if over && (lp & 0xFFFF) as u32 == HTCLIENT {
                SetCursor(LoadCursorW(null_mut(), IDC_HAND));
                return 1;
            }
            DefWindowProcW(hwnd, msg, wp, lp)
        }
        WM_CTLCOLOREDIT => {
            SetTextColor(wp as HDC, TEXT);
            SetBkColor(wp as HDC, INPUT);
            INPUT_BRUSH.load(Relaxed) as LRESULT
        }
        WM_LBUTTONUP => {
            let x = (lp & 0xFFFF) as i16 as i32;
            let y = ((lp >> 16) & 0xFFFF) as i16 as i32;
            let screen = UI.with(|u| u.borrow().screen);
            match hit(x, y, screen) {
                1 => {
                    ST.with(|c| c.borrow_mut().force = true);
                    tick(hwnd);
                }
                2 => set_screen(hwnd, 1 - screen),
                3 => UI.with(|u| {
                    let mut u = u.borrow_mut();
                    u.top = !u.top;
                }),
                4 => {
                    apply(hwnd);
                    set_screen(hwnd, 0);
                    tick(hwnd);
                }
                _ => {}
            }
            0
        }
        WM_COMMAND => {
            let screen = UI.with(|u| u.borrow().screen);
            match (wp & 0xFFFF) as isize {
                1 if screen == 1 => {
                    apply(hwnd); // Enter
                    set_screen(hwnd, 0);
                    tick(hwnd);
                }
                2 if screen == 1 => set_screen(hwnd, 0), // Esc
                _ => {}
            }
            0
        }
        WM_DESTROY => {
            tray_notify(hwnd, NIM_DELETE, 0x888888, "");
            PostQuitMessage(0);
            0
        }
        _ => DefWindowProcW(hwnd, msg, wp, lp),
    }
}

fn main() {
    unsafe {
        let _mx = CreateMutexW(null(), 0, w("Local\\OutageWidgetSingleton").as_ptr());
        if GetLastError() == ERROR_ALREADY_EXISTS {
            let other = FindWindowW(w(CLASS_NAME).as_ptr(), null());
            if !other.is_null() {
                show_window(other);
            }
            return;
        }
        TASKBAR_MSG.store(RegisterWindowMessageW(w("TaskbarCreated").as_ptr()), Relaxed);
        ST.with(|c| *c.borrow_mut() = load_state());
        let hi = GetModuleHandleW(null());
        let cls = w(CLASS_NAME);
        let wc = WNDCLASSW {
            style: 0,
            lpfnWndProc: Some(wndproc),
            cbClsExtra: 0,
            cbWndExtra: 0,
            hInstance: hi,
            hIcon: null_mut(),
            hCursor: LoadCursorW(null_mut(), IDC_ARROW),
            hbrBackground: null_mut(),
            lpszMenuName: null(),
            lpszClassName: cls.as_ptr(),
        };
        RegisterClassW(&wc);
        let style = WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX | WS_CLIPCHILDREN;
        let mut r = RECT { left: 0, top: 0, right: CW, bottom: CH };
        AdjustWindowRect(&mut r, style, 0);
        let hwnd = CreateWindowExW(
            0,
            cls.as_ptr(),
            w("Світло • Прикарпаття").as_ptr(),
            style,
            CW_USEDEFAULT,
            CW_USEDEFAULT,
            r.right - r.left,
            r.bottom - r.top,
            null_mut(),
            null_mut(),
            hi,
            null(),
        );
        if hwnd.is_null() {
            return;
        }
        // темний заголовок вікна (Windows 10/11); помилки ігноруємо
        let dark: i32 = 1;
        DwmSetWindowAttribute(hwnd, 20, &dark as *const i32 as *const c_void, 4);
        let cap: u32 = BG;
        DwmSetWindowAttribute(hwnd, 35, &cap as *const u32 as *const c_void, 4);
        let tcol: u32 = TEXT;
        DwmSetWindowAttribute(hwnd, 36, &tcol as *const u32 as *const c_void, 4);
        if !std::env::args().any(|a| a == "--hidden") {
            ShowWindow(hwnd, SW_SHOW);
        }
        let mut msg: MSG = std::mem::zeroed();
        while GetMessageW(&mut msg, null_mut(), 0, 0) > 0 {
            if IsDialogMessageW(hwnd, &msg) == 0 {
                TranslateMessage(&msg);
                DispatchMessageW(&msg);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn parse_and_merge() {
        let j = r#"{"current":{"queue":"5","subQueue":"2","hasQueue":"yes"},"schedule":[
        {"eventDate":"11.12.2026","queues":{"5.2":[{"from":"11:30","to":"15:00","status":1},{"from":"20:00","to":"22:00","status":1}]}},
        {"eventDate":"12.12.2026","queues":{"5.2":[{"from":"06:00","to":"08:00","status":1},{"from":"15:00","to":"18:00","status":1},{"from":"22:00","to":"00:00","status":1}]}}]}"#;
        let p = parse_resp(j).unwrap();
        assert_eq!(p.queue, "5.2");
        assert_eq!(p.days.len(), 2);
        assert_eq!(p.days[0].1, vec![(690, 900), (1200, 1320)]);
        assert_eq!(p.days[1].1[2], (1320, 1440));
        let iv = intervals(&p.days);
        assert_eq!(iv.len(), 5);
        assert_eq!(days_from_civil(2026, 12, 12) - days_from_civil(2026, 12, 11), 1);
        assert_eq!(civil_from_days(days_from_civil(2026, 12, 12)), (2026, 12, 12));
        assert_eq!(fmt_hm(iv[0].0), "11:30");
        assert_eq!(url_enc("Івано,13"), "%D0%86%D0%B2%D0%B0%D0%BD%D0%BE%2C13");
    }
}
