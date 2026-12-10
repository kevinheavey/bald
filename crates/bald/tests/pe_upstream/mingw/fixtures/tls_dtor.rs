//! CRT and C++ ABI destructor registration from the MinGW-w64 EXE tests.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};
use runtime::{Handle, check, thread};

unsafe extern "C" {
    fn __tlregdtor(callback: extern "C" fn()) -> i32;
    static __mingw_register_thread_local_exe_atexit_callback_ptr: Option<extern "C" fn()>;

    #[cfg(any(cxa, cpp))]
    #[cfg_attr(cxa, link_name = "__mingw_cxa_atexit")]
    #[cfg_attr(cpp, link_name = "__cxa_thread_atexit")]
    fn register_cxa(callback: extern "C" fn(Handle), object: Handle, dso: Handle) -> i32;
}

static MAIN_SUCCESS: AtomicBool = AtomicBool::new(false);
static THREAD_DTORS: AtomicU32 = AtomicU32::new(0);
static PROCESS_DTORS: AtomicU32 = AtomicU32::new(0);
const OBJECT: Handle = 42usize as Handle;

extern "C" fn process_dtor() {
    check(PROCESS_DTORS.fetch_add(1, Relaxed) == 0);
    runtime::write_stdout(b"process destructor\r\n");
    if cfg!(ordering) {
        runtime::terminate(u32::from(!MAIN_SUCCESS.load(Relaxed)));
    }
}

extern "C" fn thread_dtor() {
    THREAD_DTORS.fetch_add(1, Relaxed);
}

extern "C" fn wrong_order() {
    runtime::write_stdout(b"atexit ran before the destructor\r\n");
    runtime::terminate(1);
}

extern "C" fn object_dtor(object: Handle) {
    check(object == OBJECT);
    process_dtor();
}

extern "system" fn worker(_: Handle) -> u32 {
    unsafe { __tlregdtor(thread_dtor) as u32 }
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    #[cfg(ordering)]
    {
        check(unsafe { runtime::atexit(wrong_order) } == 0);
        #[cfg(any(cxa, cpp))]
        check(unsafe { register_cxa(object_dtor, OBJECT, null_mut()) } == 0);
        #[cfg(not(any(cxa, cpp)))]
        check(unsafe { __tlregdtor(process_dtor) } == 0);
        check(unsafe { runtime::atexit(wrong_order) } == 0);
        MAIN_SUCCESS.store(true, Relaxed);
        1
    }
    #[cfg(not(ordering))]
    {
        check(unsafe { __mingw_register_thread_local_exe_atexit_callback_ptr.is_some() });
        check(unsafe { __tlregdtor(process_dtor) } == 0);
        thread(worker, null_mut());
        check(THREAD_DTORS.load(Relaxed) == 1);
        check(PROCESS_DTORS.load(Relaxed) == 0);
        0
    }
}
