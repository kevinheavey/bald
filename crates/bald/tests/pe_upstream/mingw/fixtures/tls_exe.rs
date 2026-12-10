//! Native loader TLS notifications in an executable or a statically imported DLL.
#![no_std]
#![allow(dead_code, unused_imports)]

mod runtime;

use core::ptr::null_mut;
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};
use runtime::{Handle, PROCESS_ATTACH, PROCESS_DETACH, THREAD_ATTACH, THREAD_DETACH, check, thread};

static PROCESS: AtomicU32 = AtomicU32::new(0);
static ATTACH: AtomicU32 = AtomicU32::new(0);
static DETACH: AtomicU32 = AtomicU32::new(0);

#[cfg(not(consumer))]
extern "system" fn callback(_: Handle, reason: u32, _: Handle) {
    match reason {
        PROCESS_ATTACH => {
            PROCESS.fetch_add(1, Relaxed);
        }
        THREAD_ATTACH => {
            ATTACH.fetch_add(1, Relaxed);
        }
        THREAD_DETACH => {
            DETACH.fetch_add(1, Relaxed);
        }
        PROCESS_DETACH if cfg!(process_detach) => {
            runtime::write_stdout(b"native process detach\r\n");
            runtime::terminate(if PROCESS.load(Relaxed) == 1 { 0 } else { 1 });
        }
        _ => {}
    }
}

#[cfg(not(consumer))]
#[used]
#[unsafe(link_section = ".CRT$XLB")]
static CALLBACK: extern "system" fn(Handle, u32, Handle) = callback;

#[cfg(dll)]
#[unsafe(no_mangle)]
extern "C" fn tls_count(reason: u32) -> u32 {
    match reason {
        PROCESS_ATTACH => PROCESS.load(Relaxed),
        THREAD_ATTACH => ATTACH.load(Relaxed),
        THREAD_DETACH => DETACH.load(Relaxed),
        _ => 0,
    }
}

#[cfg(consumer)]
unsafe extern "C" {
    fn tls_count(reason: u32) -> u32;
}

#[cfg(not(dll))]
fn count(reason: u32) -> u32 {
    #[cfg(consumer)]
    return unsafe { tls_count(reason) };
    #[cfg(not(consumer))]
    match reason {
        PROCESS_ATTACH => PROCESS.load(Relaxed),
        THREAD_ATTACH => ATTACH.load(Relaxed),
        THREAD_DETACH => DETACH.load(Relaxed),
        _ => 0,
    }
}

#[cfg(not(dll))]
extern "system" fn worker(_: Handle) -> u32 {
    u32::from(count(THREAD_ATTACH) != 1 || count(THREAD_DETACH) != 0)
}

#[cfg(not(dll))]
#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    check(count(PROCESS_ATTACH) == 1);
    if cfg!(process_detach) {
        // The process-detach callback must change this status.
        return 1;
    }
    check(count(THREAD_ATTACH) == 0 && count(THREAD_DETACH) == 0);
    thread(worker, null_mut());
    check(count(THREAD_ATTACH) == 1 && count(THREAD_DETACH) == 1);
    0
}
