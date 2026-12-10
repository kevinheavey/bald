//! MinGW-w64 t_tls_exe_dyn: the CRT initializes the executable's TLS.
#![no_std]

mod runtime;

use core::sync::atomic::{AtomicU32, Ordering::Relaxed};
use runtime::{Handle, check};

static INITIALIZATIONS: AtomicU32 = AtomicU32::new(0);

extern "C" fn initialize() {
    INITIALIZATIONS.fetch_add(1, Relaxed);
}

#[used]
#[unsafe(link_section = ".CRT$XDB")]
static INITIALIZER: extern "C" fn() = initialize;

extern "system" fn worker(_: Handle) -> u32 {
    u32::from(INITIALIZATIONS.load(Relaxed) != 2)
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    check(INITIALIZATIONS.load(Relaxed) == 1);
    runtime::thread(worker, core::ptr::null_mut());
    check(INITIALIZATIONS.load(Relaxed) == 2);
    0
}
