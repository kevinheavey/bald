//! MinGW-w64 t_time: CRT clock entry points, DST, and post-2038 conversion.
#![no_std]

mod runtime;

use core::ffi::{CStr, c_char};
use runtime::check;

#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
struct Tm {
    sec: i32,
    min: i32,
    hour: i32,
    mday: i32,
    mon: i32,
    year: i32,
    wday: i32,
    yday: i32,
    dst: i32,
}

#[repr(C)]
struct Timeb<T> {
    time: T,
    milliseconds: u16,
    timezone: i16,
    dst: i16,
}

unsafe extern "C" {
    fn _time32(out: *mut i32) -> i32;
    fn _time64(out: *mut i64) -> i64;
    fn _ftime32(out: *mut Timeb<i32>);
    fn _ftime64(out: *mut Timeb<i64>);
    fn ftime32(out: *mut Timeb<i32>) -> i32;
    fn ftime64(out: *mut Timeb<i64>) -> i32;
    fn _localtime32(input: *const i32) -> *const Tm;
    fn _localtime64(input: *const i64) -> *const Tm;
    fn _mktime32(input: *mut Tm) -> i32;
    fn _mktime64(input: *mut Tm) -> i64;
    fn _ctime64(input: *const i64) -> *const c_char;
    fn _wctime64(input: *const i64) -> *const u16;
    fn _putenv(env: *const c_char) -> i32;
    fn _tzset();
    fn __dstbias() -> *mut i32;
}

fn timezone(spec: &CStr, bias: i32) {
    unsafe {
        check(_putenv(spec.as_ptr()) == 0);
        *__dstbias() = bias;
        _tzset();
    }
}

fn local32(timestamp: i32) -> Tm {
    let ptr = unsafe { _localtime32(&timestamp) };
    check(!ptr.is_null());
    unsafe { *ptr }
}

fn local64(timestamp: i64) -> Tm {
    let ptr = unsafe { _localtime64(&timestamp) };
    check(!ptr.is_null());
    unsafe { *ptr }
}

fn current_time() {
    let (mut narrow, mut wide) = (0, 0);
    check(unsafe { _time32(&mut narrow) } == narrow);
    check(unsafe { _time64(&mut wide) } == wide);
    check(narrow > 0 && (wide - i64::from(narrow)).abs() <= 2);
    let mut tb32 = Timeb { time: 0, milliseconds: 1000, timezone: 0, dst: 0 };
    let mut tb64 = Timeb { time: 0, milliseconds: 1000, timezone: 0, dst: 0 };
    unsafe {
        _ftime32(&mut tb32);
        _ftime64(&mut tb64);
        check(tb32.time >= narrow && tb64.time >= wide && tb32.milliseconds < 1000 && tb64.milliseconds < 1000);
        check(ftime32(&mut tb32) == 0 && ftime64(&mut tb64) == 0);
        check(tb32.time >= narrow && tb64.time >= wide && tb32.milliseconds < 1000 && tb64.milliseconds < 1000);
    }
    let mut local = local32(narrow);
    let original = local;
    check(unsafe { _mktime32(&mut local) } == narrow && local == original);
    check(local64(i64::from(narrow)) == original);
}

fn pacific_time() {
    timezone(c"TZ=PST8PDT", -3600);
    for (timestamp, month, day, hour, dst) in [
        (1112520600, 4, 3, 1, 0),
        (1112524200, 4, 3, 3, 1),
        (1130657400, 10, 30, 0, 1),
        (1130661000, 10, 30, 1, 1),
        (1130664600, 10, 30, 1, 0),
        (1130668200, 10, 30, 2, 0),
        (1130671800, 10, 30, 3, 0),
    ] {
        let local = local32(timestamp);
        check(local.year + 1900 == 2005 && local.mon + 1 == month && local.mday == day);
        check(local.hour == hour && local.min == 30 && local.sec == 0 && local.dst == dst);
        check(local64(i64::from(timestamp)) == local);
        let mut narrow = local;
        let mut wide = local;
        if cfg!(ucrt) {
            check(unsafe { _mktime32(&mut narrow) } == timestamp && narrow == local);
            check(unsafe { _mktime64(&mut wide) } == i64::from(timestamp) && wide == local);
        }
    }
}

fn future_time() {
    timezone(c"TZ=UTC0", 0);
    let timestamp = 1i64 << 33;
    let text = b"Wed Mar 16 12:56:32 2242\n\0";
    let ascii = unsafe { _ctime64(&timestamp) };
    check(!ascii.is_null() && unsafe { CStr::from_ptr(ascii).to_bytes_with_nul() } == text);
    let wide = unsafe { _wctime64(&timestamp) };
    check(!wide.is_null());
    for (i, &char) in text.iter().enumerate() {
        check(unsafe { *wide.add(i) } == u16::from(char));
    }

    let start = Tm { sec: 32, min: 56, hour: 12, mday: 16, mon: 2, year: 342, wday: 3, yday: 74, dst: 0 };
    let mut time = local64(timestamp);
    check(time == start);
    check(unsafe { _mktime64(&mut time) } == timestamp && time == start);
    time.min = 66;
    check(unsafe { _mktime64(&mut time) } == timestamp + 600);
    check(time == Tm { min: 6, hour: 13, ..start });
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    timezone(c"TZ=UTC0", 0);
    current_time();
    pacific_time();
    future_time();
    0
}
