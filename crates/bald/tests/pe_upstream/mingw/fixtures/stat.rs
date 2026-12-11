//! MinGW-w64 stat/fstat layouts, path handling, and timestamp round trips.
#![no_std]
#![allow(dead_code, unused_imports, unused_macros)]

mod runtime;

use core::ffi::{CStr, c_char};
use core::ptr::{null, null_mut};
use runtime::{Handle, check};

#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
struct StatHeader {
    device: u32,
    inode: u16,
    mode: u16,
    links: i16,
    uid: i16,
    gid: i16,
    rdev: u32,
}

#[repr(C)]
struct Stat<S, T> {
    header: StatHeader,
    size: S,
    times: [T; 3],
}

type Stat32 = Stat<i32, i32>;
type Stat32i64 = Stat<i64, i32>;
type Stat64i32 = Stat<i32, i64>;
type Stat64 = Stat<i64, i64>;

const MASK: u16 = 0xf000;
const DIRECTORY: u16 = 0x4000;
const CHARACTER: u16 = 0x2000;
const REGULAR: u16 = 0x8000;

unsafe extern "C" {
    fn _errno() -> *mut i32;
    fn _open_osfhandle(handle: isize, flags: i32) -> i32;
    fn _close(fd: i32) -> i32;
    fn _fileno(file: Handle) -> i32;
    fn tmpfile() -> Handle;
    fn fclose(file: Handle) -> i32;
    fn _putenv(value: *const c_char) -> i32;
    fn _tzset();
    fn _futime32(fd: i32, times: *const [i32; 2]) -> i32;
    fn _futime64(fd: i32, times: *const [i64; 2]) -> i32;
    fn stat64(path: *const c_char, stat: *mut Stat64) -> i32;
    fn stat64i32(path: *const c_char, stat: *mut Stat64i32) -> i32;
    fn fstat64(fd: i32, stat: *mut Stat64) -> i32;
    fn fstat64i32(fd: i32, stat: *mut Stat64i32) -> i32;
    fn wstat64i32(path: *const u16, stat: *mut Stat64i32) -> i32;
    fn _stat32(path: *const c_char, stat: *mut Stat32) -> i32;
    fn _stat32i64(path: *const c_char, stat: *mut Stat32i64) -> i32;
    fn _stat64(path: *const c_char, stat: *mut Stat64) -> i32;
    fn _stat64i32(path: *const c_char, stat: *mut Stat64i32) -> i32;
    fn _fstat32(fd: i32, stat: *mut Stat32) -> i32;
    fn _fstat32i64(fd: i32, stat: *mut Stat32i64) -> i32;
    fn _fstat64(fd: i32, stat: *mut Stat64) -> i32;
    fn _fstat64i32(fd: i32, stat: *mut Stat64i32) -> i32;
    fn _wstat32(path: *const u16, stat: *mut Stat32) -> i32;
    fn _wstat32i64(path: *const u16, stat: *mut Stat32i64) -> i32;
    fn _wstat64(path: *const u16, stat: *mut Stat64) -> i32;
    fn _wstat64i32(path: *const u16, stat: *mut Stat64i32) -> i32;
}

unsafe extern "system" {
    fn CreateFileA(
        path: *const c_char,
        access: u32,
        share: u32,
        security: Handle,
        disposition: u32,
        flags: u32,
        template: Handle,
    ) -> Handle;
    fn GetWindowsDirectoryA(output: *mut u8, size: u32) -> u32;
    fn GetWindowsDirectoryW(output: *mut u16, size: u32) -> u32;
}

fn read_stat<A, S, T>(function: unsafe extern "C" fn(A, *mut Stat<S, T>) -> i32, arg: A) -> Stat<S, T>
where
    S: Default,
    T: Default + Copy,
{
    let mut output = Stat {
        header: StatHeader { device: 0, inode: 0, mode: 0, links: 0, uid: 0, gid: 0, rdev: 0 },
        size: S::default(),
        times: [T::default(); 3],
    };
    unsafe {
        *_errno() = 0;
        check(function(arg, &mut output) == 0);
    }
    output
}

macro_rules! compare_all {
    ($arg:expr, $small:ident, $size:ident, $time:ident, $large:ident) => {{
        let small = read_stat($small, $arg);
        let size = read_stat($size, $arg);
        let time = read_stat($time, $arg);
        let large = read_stat($large, $arg);
        check(small.header == large.header && size.header == large.header && time.header == large.header);
        check(u64::from(small.size as u32) == large.size as u64);
        check(size.size == large.size && u64::from(time.size as u32) == large.size as u64);
        check(small.times.map(i64::from) == large.times && size.times.map(i64::from) == large.times);
        check(time.times == large.times);
        large
    }};
}

#[cfg(path_all)]
fn testcase() {
    let stat = compare_all!(c"fixture.txt".as_ptr(), _stat32, _stat32i64, _stat64i32, _stat64);
    check(stat.size == 10 && stat.header.mode & MASK == REGULAR);
}

#[cfg(fd_all)]
fn testcase() {
    let stat = compare_all!(0, _fstat32, _fstat32i64, _fstat64i32, _fstat64);
    check(stat.header.mode & MASK != DIRECTORY);
}

#[cfg(wide_all)]
#[unsafe(no_mangle)]
extern "C" fn wmain(argc: i32, argv: *const *const u16) -> i32 {
    check(argc == 2);
    let file = unsafe { *argv.add(1) };
    let stat = compare_all!(file, _wstat32, _wstat32i64, _wstat64i32, _wstat64);
    check(stat.size == 10 && stat.header.mode & MASK == REGULAR);
    0
}

fn path_mode(path: *const c_char) -> u16 {
    let large = read_stat(stat64, path);
    if !cfg!(large_file) {
        let narrow = read_stat(stat64i32, path);
        check(narrow.header.mode == large.header.mode);
    }
    large.header.mode & MASK
}

#[cfg(path)]
fn testcase() {
    check(path_mode(c"fixture.txt".as_ptr()) == REGULAR);
    if cfg!(native_runtime) {
        check(path_mode(c"nul".as_ptr()) == CHARACTER);
        check(path_mode(c"NUL".as_ptr()) == CHARACTER);
    }
    let mut windows = [0u8; 261];
    let len = unsafe { GetWindowsDirectoryA(windows.as_mut_ptr(), windows.len() as u32) } as usize;
    check(len > 0 && len < windows.len());
    for prefix in [
        c"\\\\.\\",
        c"\\\\?\\",
        c"\\\\.\\Global\\",
        c"\\\\?\\Global\\",
        c"\\\\.\\GLOBALROOT\\??\\",
        c"\\\\?\\GLOBALROOT\\??\\",
        c"\\\\.\\GLOBALROOT\\DosDevices\\",
        c"\\\\?\\GLOBALROOT\\DosDevices\\",
        c"\\\\.\\GLOBALROOT\\GLOBAL??\\",
        c"\\\\?\\GLOBALROOT\\GLOBAL??\\",
        c"\\\\.\\GLOBALROOT\\GLOBAL??\\GLOBALROOT\\??\\",
        c"\\\\?\\GLOBALROOT\\GLOBAL??\\GLOBALROOT\\??\\",
    ]
    .into_iter()
    .take(if cfg!(native_runtime) { 12 } else { 2 })
    {
        let mut name = [0u8; 320];
        let prefix = prefix.to_bytes();
        check(prefix.len() + len < name.len());
        unsafe {
            core::ptr::copy_nonoverlapping(prefix.as_ptr(), name.as_mut_ptr(), prefix.len());
            core::ptr::copy_nonoverlapping(windows.as_ptr(), name.as_mut_ptr().add(prefix.len()), len);
        }
        check(path_mode(name.as_ptr().cast()) == DIRECTORY);
    }
}

#[cfg(slash)]
fn testcase() {
    let mut windows = [0u8; 262];
    let len = unsafe { GetWindowsDirectoryA(windows.as_mut_ptr(), 260) } as usize;
    check(len > 0 && len < 260);
    unsafe { *windows.as_mut_ptr().add(len) = b'\\' };
    for ptr in [windows.as_ptr().cast(), c"c:\\".as_ptr(), c"\\".as_ptr(), c"/".as_ptr()] {
        check(read_stat(stat64i32, ptr).header.mode & MASK == DIRECTORY);
    }
    let mut wide = [0u16; 262];
    let len = unsafe { GetWindowsDirectoryW(wide.as_mut_ptr(), 260) } as usize;
    check(len > 0 && len < 260);
    unsafe { *wide.as_mut_ptr().add(len) = u16::from(b'\\') };
    for ptr in [wide.as_ptr(), [99u16, 58, 92, 0].as_ptr(), [92u16, 0].as_ptr(), [47u16, 0].as_ptr()] {
        check(read_stat(wstat64i32, ptr).header.mode & MASK == DIRECTORY);
    }
}

#[cfg(fd)]
fn testcase() {
    let stdin = read_stat(fstat64, 0);
    check(stdin.header.mode & MASK != DIRECTORY);
    if !cfg!(large_file) {
        check(read_stat(fstat64i32, 0).header.mode & MASK != DIRECTORY);
    }
    if !cfg!(native_runtime) {
        return;
    }
    // The host harness owns the directory and cleans it up on failure.
    let handle = unsafe { CreateFileA(c"subdir".as_ptr(), 0x80, 7, null_mut(), 3, 0x02000000, null_mut()) };
    check(handle as isize != -1);
    let fd = unsafe { _open_osfhandle(handle as isize, 0) };
    check(fd >= 0);
    check(read_stat(fstat64, fd).header.mode & MASK == DIRECTORY);
    if !cfg!(large_file) {
        check(read_stat(fstat64i32, fd).header.mode & MASK == DIRECTORY);
    }
    check(unsafe { _close(fd) } == 0);
}

#[cfg(utime)]
fn testcase() {
    let stream = unsafe { tmpfile() };
    check(!stream.is_null());
    let fd = unsafe { _fileno(stream) };
    check(fd >= 0);
    unsafe {
        check(_putenv(c"TZ=+04:05:06".as_ptr()) == 0);
        _tzset();
    }
    for (atime, mtime, time32) in
        [(0x2ffffff0, 0x4ffffff0, false), (0x2fffff00, 0x4fffff00, true), (0x2ffff000, 0x4ffff000, false)]
    {
        if time32 {
            check(unsafe { _futime32(fd, &[atime as i32, mtime as i32]) } == 0);
        } else {
            check(unsafe { _futime64(fd, &[atime, mtime]) } == 0);
        }
        check(read_stat(fstat64i32, fd).times[1] == mtime);
        check(i64::from(read_stat(_fstat32, fd).times[1]) == mtime);
        check(read_stat(_fstat64, fd).times[1] == mtime);
    }
    if cfg!(native_runtime) {
        check(unsafe { _futime64(fd, &[0x13ffff000, 0x15ffff000]) } == 0);
        check(read_stat(_fstat64, fd).times[1] == 0x15ffff000);
    }
    check(unsafe { fclose(stream) } == 0);
}

#[cfg(not(wide_all))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    testcase();
    0
}
