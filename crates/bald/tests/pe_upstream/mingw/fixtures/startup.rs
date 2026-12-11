//! MinGW-w64 CRT versions of t_main, t_main_assert, t_main_cpp,
//! t_winmain, t_winmain_assert, t_municode, and t_tmain.
#![no_std]

mod runtime;

use core::ffi::c_char;
#[cfg(gui)]
use core::ffi::c_void;

#[cfg(not(any(gui, tmain)))]
#[unsafe(no_mangle)]
extern "C" fn main(argc: i32, argv: *const *const c_char) -> i32 {
    if cfg!(municode) {
        return 1;
    }
    if cfg!(check_argv) {
        runtime::check(argc >= 1 && !argv.is_null() && unsafe { !(*argv).is_null() });
    } else {
        unsafe { runtime::puts(c"Hallo world!".as_ptr()) };
    }
    0
}

#[cfg(any(municode, tmain))]
#[unsafe(no_mangle)]
extern "C" fn wmain() -> i32 {
    if cfg!(tmain) {
        // The _tmain fixture refers to wmain from within the same function.
        let mut entry = wmain as extern "C" fn() -> i32;
        unsafe { core::ptr::write_volatile(&raw mut entry, wmain) };
    }
    0
}

#[cfg(gui)]
#[unsafe(no_mangle)]
extern "system" fn WinMain(_: *mut c_void, _: *mut c_void, command: *const c_char, _: i32) -> i32 {
    runtime::check(!command.is_null());
    0
}
