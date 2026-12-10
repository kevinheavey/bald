//! MinGW-w64 t_noatexit_dll.
#![no_std]

mod runtime;

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let module = runtime::load(c"libnoatexit.dll");
    let pointer = runtime::symbol(module, c"is_atexit_included");
    let included: extern "C" fn() -> i32 = unsafe { core::mem::transmute(pointer) };
    runtime::check(included() == 0);
    runtime::check(unsafe { runtime::FreeLibrary(module) } != 0);
    0
}
