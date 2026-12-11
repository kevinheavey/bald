//! The MinGW-w64 t_tls_dll assertions, compiled once per provider kind.
#![no_std]

mod runtime;

use core::ffi::{CStr, c_char};
use core::ptr::null_mut;
use runtime::{Handle, check, symbol, thread};

type Get = extern "C" fn() -> u32;
type Set = extern "C" fn(*mut u32);
type Register = extern "C" fn() -> i32;

extern "system" fn worker(register: Handle) -> u32 {
    if register.is_null() {
        return 0;
    }
    let register: Register = unsafe { core::mem::transmute(register) };
    register() as u32
}

#[unsafe(no_mangle)]
extern "C" fn main(argc: i32, argv: *const *const c_char) -> i32 {
    check(argc == 2);
    let name = unsafe { CStr::from_ptr(*argv.add(1)) };
    let module = runtime::load(name);
    let process: Get = unsafe { core::mem::transmute(symbol(module, c"process_attaches")) };
    let threads: Get = unsafe { core::mem::transmute(symbol(module, c"thread_attaches")) };
    let set_process: Set = unsafe { core::mem::transmute(symbol(module, c"set_process_counter")) };
    let set_thread: Set = unsafe { core::mem::transmute(symbol(module, c"set_thread_counter")) };
    let mut process_detach = 0;
    let mut thread_detach = 0;
    set_process(&mut process_detach);
    set_thread(&mut thread_detach);
    let register = if cfg!(thread_callback) {
        let pointer = symbol(module, c"register_thread");
        let register: Register = unsafe { core::mem::transmute(pointer) };
        check(register() == 0);
        pointer.cast_mut()
    } else {
        null_mut()
    };

    check(process() == u32::from(cfg!(any(native, dynamic))));
    check(threads() == 0);
    check(process_detach == 0 && thread_detach == 0);
    thread(worker, register);
    check(threads() == u32::from(cfg!(native)));
    let expected_attach = if cfg!(dynamic) { 2 } else { u32::from(cfg!(native)) };
    check(process() == expected_attach);
    check(thread_detach == u32::from(cfg!(any(native, thread_callback, key_callback))));
    check(process_detach == 0);
    check(unsafe { runtime::FreeLibrary(module) } != 0);
    check(process_detach == u32::from(cfg!(any(native, process_callback))));
    let expected_detach = if cfg!(thread_callback) { 2 } else { u32::from(cfg!(any(native, key_callback))) };
    check(thread_detach == expected_detach);
    0
}
