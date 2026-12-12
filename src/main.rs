// Віджет графіків відключень світла — Прикарпаттяобленерго (be-svitlo.oe.if.ua)
// Чистий Win32 + WinHTTP, без фреймворків. Один таймер, без фонових опитувань:
// мережа використовується лише у вікні оновлення. Час береться з годинника ПК.
#![windows_subsystem = "windows"]

use serde_json::Value;
use std::cell::RefCell;
use std::ffi::c_void;
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicU32, Ordering::Relaxed};
use windows_sys::Win32::Foundation::*;
use windows_sys::Win32::Graphics::Gdi::*;
use windows_sys::Win32::Networking::WinHttp::*;
use windows_sys::Win32::System::LibraryLoader::GetModuleHandleW;
use windows_sys::Win32::System::SystemInformation::GetLocalTime;
use windows_sys::Win32::System::Threading::CreateMutexW;
use windows_sys::Win32::UI::Shell::*;
use windows_sys::Win32::UI::WindowsAndMessaging::*;

const HOST: &str = "be-svitlo.oe.if.ua";
const PATH: &str = "/schedule-by-search";
const PRE: i64 = 180; // секунд: вікно підключення перед моментом оновлення

const ID_SAVE: isize = 101;
const ID_NOW: isize = 102;
const ID_TOP: isize = 103;
const WM_FETCHED: u32 = WM_APP + 1;
const WM_TRAY: u32 = WM_APP + 2;
const TIMER_ID: usize = 1;
const CLASS_NAME: &str = "OutageWidgetWnd";

// індекси елементів керування
const A_ADDR: usize = 0;
const A_INT: usize = 1;
const A_WARN: usize = 2;
const A_TOP: usize = 3;
const L_Q: usize = 4;
const L_STATE: usize = 5;
const L_NEXT: usize = 6;
const L_DAY: usize = 7;
const L_UPD: usize = 8;
const ZERO: AtomicIsize = AtomicIsize::new(0);
static HW: [AtomicIsize; 9] = [ZERO; 9];
static STATE_COLOR: AtomicU32 = AtomicU32::new(0x888888);
static TRAY_OK: AtomicBool = AtomicBool::new(false);
static TRAY_ERR: AtomicU32 = AtomicU32::new(0);
static TASKBAR_MSG: AtomicU32 = AtomicU32::new(0);

fn hw(i: usize) -> HWND {
    HW[i].load(Relaxed) as HWND
}

fn w(s: &str) -> Vec<u16> {
    s.encode_utf16().chain(std::iter::once(0)).collect()
}

fn set_text(i: usize, s: &str) {
    unsafe {
        SetWindowTextW(hw(i), w(s).as_ptr());
    }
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
    let mut view = view;
    if !TRAY_OK.load(Relaxed) {
        view.upd += &format!("\r\nІконку в треї не створено (код {}).", TRAY_ERR.load(Relaxed));
    }
    set_text(L_Q, &view.q);
    set_text(L_STATE, &view.state);
    set_text(L_NEXT, &view.next);
    set_text(L_DAY, &view.day);
    set_text(L_UPD, &view.upd);
    STATE_COLOR.store(view.color, Relaxed);
    unsafe {
        InvalidateRect(hw(L_STATE), null(), 1);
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
    let addr = get_text(A_ADDR).split(',').map(|x| x.trim()).collect::<Vec<_>>().join(",");
    let interval = get_text(A_INT).trim().parse::<i64>().ok().map(|x| x.clamp(5, 1440));
    let mut warn: Vec<i64> = get_text(A_WARN)
        .split(',')
        .filter_map(|x| x.trim().parse().ok())
        .collect();
    warn.sort_by(|a, b| b.cmp(a));
    warn.dedup();
    let top = unsafe { SendMessageW(hw(A_TOP), BM_GETCHECK, 0, 0) == 1 };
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
            }
            Err(e) => {
                s.msg = format!("Помилка оновлення: {}", e);
                s.retry = now + if now < due { 60 } else { 300 };
            }
        }
        save_state(&s);
    });
}

// ───────────────────────── Вікно ─────────────────────────
unsafe fn ctl(
    class: &str,
    text: &str,
    style: u32,
    r: (i32, i32, i32, i32),
    parent: HWND,
    id: isize,
    font: HFONT,
) -> HWND {
    let h = CreateWindowExW(
        0,
        w(class).as_ptr(),
        w(text).as_ptr(),
        WS_CHILD | WS_VISIBLE | style,
        r.0,
        r.1,
        r.2,
        r.3,
        parent,
        id as HMENU,
        GetModuleHandleW(null()),
        null(),
    );
    SendMessageW(h, WM_SETFONT, font as usize, 1);
    h
}

unsafe fn font(h: i32, weight: i32) -> HFONT {
    CreateFontW(h, 0, 0, 0, weight, 0, 0, 0, 1, 0, 0, 5, 0, w("Segoe UI").as_ptr())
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
    let f = font(-15, 400);
    let fb = font(-22, 700);
    let tab = WS_TABSTOP;
    let edit = WS_BORDER | tab | ES_AUTOHSCROLL as u32;
    ctl("STATIC", "Адреса:", 0, (10, 12, 56, 20), hwnd, 0, f);
    HW[A_ADDR].store(ctl("EDIT", &addr, edit, (68, 10, 322, 24), hwnd, 0, f) as isize, Relaxed);
    ctl("STATIC", "Формат: Івано-Франківськ,Вулиця,№", 0, (68, 36, 322, 18), hwnd, 0, f);
    ctl("STATIC", "Оновл. (хв):", 0, (10, 64, 82, 20), hwnd, 0, f);
    HW[A_INT].store(
        ctl("EDIT", &interval, edit | ES_NUMBER as u32, (94, 62, 46, 24), hwnd, 0, f) as isize,
        Relaxed,
    );
    ctl("STATIC", "Попередити (хв):", 0, (150, 64, 126, 20), hwnd, 0, f);
    HW[A_WARN].store(ctl("EDIT", &warn, edit, (280, 62, 90, 24), hwnd, 0, f) as isize, Relaxed);
    ctl("BUTTON", "Зберегти", tab | BS_DEFPUSHBUTTON as u32, (10, 94, 90, 28), hwnd, ID_SAVE, f);
    ctl("BUTTON", "Оновити зараз", tab | BS_PUSHBUTTON as u32, (106, 94, 110, 28), hwnd, ID_NOW, f);
    let cb = ctl("BUTTON", "Поверх вікон", tab | BS_AUTOCHECKBOX as u32, (228, 96, 150, 24), hwnd, ID_TOP, f);
    SendMessageW(cb, BM_SETCHECK, top as usize, 0);
    HW[A_TOP].store(cb as isize, Relaxed);
    HW[L_Q].store(ctl("STATIC", "", 0, (10, 130, 380, 18), hwnd, 0, f) as isize, Relaxed);
    HW[L_STATE].store(ctl("STATIC", "", 0, (10, 150, 380, 32), hwnd, 0, fb) as isize, Relaxed);
    HW[L_NEXT].store(ctl("STATIC", "", 0, (10, 186, 380, 40), hwnd, 0, f) as isize, Relaxed);
    HW[L_DAY].store(ctl("STATIC", "", 0, (10, 230, 380, 50), hwnd, 0, f) as isize, Relaxed);
    HW[L_UPD].store(ctl("STATIC", "", 0, (10, 284, 380, 40), hwnd, 0, f) as isize, Relaxed);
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
        WM_COMMAND => {
            match (wp & 0xFFFF) as isize {
                ID_SAVE | ID_TOP => {
                    apply(hwnd);
                    tick(hwnd);
                }
                ID_NOW => {
                    apply(hwnd);
                    ST.with(|c| c.borrow_mut().force = true);
                    tick(hwnd);
                }
                _ => {}
            }
            0
        }
        WM_TIMER => {
            tick(hwnd);
            0
        }
        WM_FETCHED => {
            on_fetched(lp);
            tick(hwnd);
            0
        }
        WM_CTLCOLORSTATIC => {
            let h = lp;
            let col = if h == HW[L_STATE].load(Relaxed) {
                Some(STATE_COLOR.load(Relaxed))
            } else if h == HW[L_Q].load(Relaxed) || h == HW[L_UPD].load(Relaxed) {
                Some(0x666666)
            } else {
                None
            };
            if let Some(c) = col {
                SetTextColor(wp as HDC, c);
                SetBkMode(wp as HDC, 1);
                return GetSysColorBrush(COLOR_BTNFACE) as LRESULT;
            }
            DefWindowProcW(hwnd, msg, wp, lp)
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
            hbrBackground: (COLOR_BTNFACE + 1) as usize as HBRUSH,
            lpszMenuName: null(),
            lpszClassName: cls.as_ptr(),
        };
        RegisterClassW(&wc);
        let style = WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX;
        let mut r = RECT { left: 0, top: 0, right: 400, bottom: 330 };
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
