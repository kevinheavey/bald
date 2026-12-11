//! Shared declarations for fixtures that use MinGW startup and the Win32 ABI.
#![allow(dead_code)]

use core::ffi::{c_char, c_void};
use core::panic::PanicInfo;

pub type Handle = *mut c_void;

unsafe extern "C" {
    pub fn abort() -> !;
    pub fn puts(value: *const c_char) -> i32;
    pub fn atexit(callback: extern "C" fn()) -> i32;
}

unsafe extern "system" {
    pub fn LoadLibraryA(name: *const c_char) -> Handle;
    pub fn GetProcAddress(module: Handle, name: *const c_char) -> *const c_void;
    pub fn FreeLibrary(module: Handle) -> i32;
    pub fn ExitProcess(code: u32) -> !;
}

#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    unsafe { abort() }
}

#[track_caller]
pub fn check(condition: bool) {
    if !condition {
        let location = core::panic::Location::caller();
        write_stdout(location.file().as_bytes());
        write_stdout(b":");
        let mut digits = [b'0'; 6];
        let mut line = location.line();
        for digit in digits.iter_mut().rev() {
            *digit += (line % 10) as u8;
            line /= 10;
        }
        write_stdout(&digits);
        write_stdout(b": fixture check failed\r\n");
        unsafe { ExitProcess(3) }
    }
}

pub fn load(name: &core::ffi::CStr) -> Handle {
    let module = unsafe { LoadLibraryA(name.as_ptr()) };
    check(!module.is_null());
    module
}

pub fn symbol(module: Handle, name: &core::ffi::CStr) -> *const c_void {
    let pointer = unsafe { GetProcAddress(module, name.as_ptr()) };
    check(!pointer.is_null());
    pointer
}

pub const PROCESS_DETACH: u32 = 0;
pub const PROCESS_ATTACH: u32 = 1;
pub const THREAD_ATTACH: u32 = 2;
pub const THREAD_DETACH: u32 = 3;
pub const INFINITE: u32 = u32::MAX;
pub type ThreadStart = extern "system" fn(Handle) -> u32;

unsafe extern "system" {
    pub fn CreateThread(
        attributes: Handle,
        stack: usize,
        start: ThreadStart,
        data: Handle,
        flags: u32,
        id: *mut u32,
    ) -> Handle;
    pub fn WaitForSingleObject(handle: Handle, timeout: u32) -> u32;
    pub fn GetExitCodeThread(thread: Handle, code: *mut u32) -> i32;
    pub fn CloseHandle(handle: Handle) -> i32;
    pub fn GetCurrentProcess() -> Handle;
    pub fn TerminateProcess(process: Handle, status: u32) -> i32;
}

pub fn thread(start: ThreadStart, arg: Handle) {
    let thread = unsafe { CreateThread(core::ptr::null_mut(), 0, start, arg, 0, core::ptr::null_mut()) };
    check(!thread.is_null());
    check(unsafe { WaitForSingleObject(thread, INFINITE) } == 0);
    let mut code = 1;
    check(unsafe { GetExitCodeThread(thread, &mut code) } != 0 && code == 0);
    check(unsafe { CloseHandle(thread) } != 0);
}

pub fn terminate(status: u32) -> ! {
    unsafe {
        TerminateProcess(GetCurrentProcess(), status);
        abort()
    }
}

unsafe extern "system" {
    fn GetStdHandle(kind: u32) -> Handle;
    fn WriteFile(file: Handle, buf: *const u8, len: u32, written: *mut u32, overlapped: Handle) -> i32;
}

/// TLS process-detach can run after the CRT has closed its stdio streams.
pub fn write_stdout(bytes: &[u8]) {
    let mut written = 0;
    unsafe {
        WriteFile(GetStdHandle(-11i32 as u32), bytes.as_ptr(), bytes.len() as u32, &mut written, core::ptr::null_mut());
    }
}
