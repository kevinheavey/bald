//! The eleven LoadLibrary/FreeLibrary providers from MinGW-w64 t_tls_dll.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering::Relaxed};
use runtime::{Handle, PROCESS_ATTACH, PROCESS_DETACH, THREAD_ATTACH, THREAD_DETACH, check};

static ATTACH: AtomicU32 = AtomicU32::new(0);
static THREADS: AtomicU32 = AtomicU32::new(0);
static PROCESS: AtomicPtr<u32> = AtomicPtr::new(null_mut());
static THREAD: AtomicPtr<u32> = AtomicPtr::new(null_mut());

fn increment(counter: &AtomicPtr<u32>) {
    let counter = counter.load(Relaxed);
    if !counter.is_null() {
        // The loader runs the callbacks serially. The consumer reads a
        // worker's counter after joining it and the process counter on unload.
        unsafe { *counter += 1 };
    }
}

#[unsafe(no_mangle)]
extern "C" fn process_attaches() -> u32 {
    ATTACH.load(Relaxed)
}

#[unsafe(no_mangle)]
extern "C" fn thread_attaches() -> u32 {
    THREADS.load(Relaxed)
}

#[unsafe(no_mangle)]
extern "C" fn set_process_counter(counter: *mut u32) {
    PROCESS.store(counter, Relaxed);
}

#[unsafe(no_mangle)]
extern "C" fn set_thread_counter(counter: *mut u32) {
    THREAD.store(counter, Relaxed);
}

#[cfg(native)]
extern "system" fn native_callback(_: Handle, reason: u32, _: Handle) {
    match reason {
        PROCESS_ATTACH => {
            ATTACH.fetch_add(1, Relaxed);
        }
        THREAD_ATTACH => {
            THREADS.fetch_add(1, Relaxed);
        }
        PROCESS_DETACH => increment(&PROCESS),
        THREAD_DETACH => increment(&THREAD),
        _ => {}
    }
}

#[cfg(native)]
#[used]
#[unsafe(link_section = ".CRT$XLB")]
static NATIVE: extern "system" fn(Handle, u32, Handle) = native_callback;

#[cfg(dynamic)]
extern "C" fn dynamic_callback() {
    ATTACH.fetch_add(1, Relaxed);
}

#[cfg(dynamic)]
#[used]
#[unsafe(link_section = ".CRT$XDB")]
static DYNAMIC: extern "C" fn() = dynamic_callback;

const OBJECT: Handle = 42usize as Handle;

extern "C" fn notify_process() {
    increment(&PROCESS);
}

extern "C" fn notify_thread() {
    increment(&THREAD);
}

extern "C" fn onexit_callback() -> i32 {
    notify_process();
    0
}

extern "C" fn process_with_object(object: Handle) {
    check(object == OBJECT);
    notify_process();
}

extern "C" fn thread_with_object(object: Handle) {
    check(object == OBJECT);
    notify_thread();
}

extern "C" fn key_with_object(object: Handle) {
    check(object == OBJECT);
    notify_thread();
}

#[cfg(process_callback)]
type CxaCallback = extern "C" fn(Handle);
#[cfg(process_callback)]
unsafe extern "C" {
    #[cfg(onexit)]
    fn _onexit(callback: extern "C" fn() -> i32) -> Option<extern "C" fn() -> i32>;

    #[cfg(any(cxa, mingw_cxa))]
    #[cfg_attr(cxa, link_name = "__cxa_atexit")]
    #[cfg_attr(mingw_cxa, link_name = "__mingw_cxa_atexit")]
    fn register_cxa(callback: CxaCallback, object: Handle, dso: Handle) -> i32;
}

#[cfg(process_callback)]
extern "C" fn register_process() {
    #[cfg(onexit)]
    check(unsafe { _onexit(onexit_callback) }.is_some());
    #[cfg(atexit)]
    check(unsafe { runtime::atexit(notify_process) } == 0);
    #[cfg(any(cxa, mingw_cxa))]
    check(unsafe { register_cxa(process_with_object, OBJECT, null_mut()) } == 0);
}

#[cfg(process_callback)]
#[used]
#[unsafe(link_section = ".ctors")]
static REGISTER_PROCESS: extern "C" fn() = register_process;

#[cfg(thread_callback)]
unsafe extern "C" {
    #[cfg(tlregdtor)]
    fn __tlregdtor(callback: extern "C" fn()) -> i32;

    #[cfg(any(cxa, mingw_cxa))]
    #[cfg_attr(cxa, link_name = "__cxa_thread_atexit")]
    #[cfg_attr(mingw_cxa, link_name = "__mingw_cxa_thread_atexit")]
    fn register_cxa_thread(callback: extern "C" fn(Handle), object: Handle, dso: Handle) -> i32;
}

#[cfg(thread_callback)]
#[unsafe(no_mangle)]
extern "C" fn register_thread() -> i32 {
    #[cfg(tlregdtor)]
    unsafe {
        __tlregdtor(notify_thread)
    }
    #[cfg(any(cxa, mingw_cxa))]
    unsafe {
        register_cxa_thread(thread_with_object, OBJECT, null_mut())
    }
}

#[cfg(key_callback)]
static KEY: AtomicU32 = AtomicU32::new(u32::MAX);

#[cfg(key_callback)]
unsafe extern "system" {
    fn TlsAlloc() -> u32;
    fn TlsFree(key: u32) -> i32;
    fn TlsSetValue(key: u32, value: Handle) -> i32;
}

#[cfg(key_callback)]
unsafe extern "C" {
    #[cfg(gcc_key)]
    #[link_name = "__mingwthr_key_dtor"]
    fn register_key(key: u32, callback: extern "C" fn(Handle)) -> i32;
    #[cfg(w64_key)]
    #[link_name = "___w64_mingwthr_add_key_dtor"]
    fn register_key(key: u32, callback: extern "C" fn(Handle)) -> i32;
}

#[cfg(key_callback)]
extern "C" fn initialize_key() {
    let key = unsafe { TlsAlloc() };
    check(key != u32::MAX);
    KEY.store(key, Relaxed);
    check(unsafe { register_key(key, key_with_object) } == 0);
}

#[cfg(key_callback)]
extern "C" fn free_key() {
    check(unsafe { TlsFree(KEY.load(Relaxed)) } != 0);
}

#[cfg(key_callback)]
#[used]
#[unsafe(link_section = ".ctors")]
static INITIALIZE_KEY: extern "C" fn() = initialize_key;

#[cfg(key_callback)]
#[used]
#[unsafe(link_section = ".dtors")]
static FREE_KEY: extern "C" fn() = free_key;

#[cfg(key_callback)]
#[unsafe(no_mangle)]
extern "system" fn DllMain(_: Handle, reason: u32, _: Handle) -> i32 {
    if reason == THREAD_ATTACH {
        check(unsafe { TlsSetValue(KEY.load(Relaxed), OBJECT) } != 0);
    }
    1
}
