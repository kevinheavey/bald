//! Each exception must leave the other language's guard before it reaches
//! the matching handler. The Rust ABI permits unwinding across each call.

use std::{cell::Cell, panic};

thread_local! {
    static DROPS: Cell<i32> = const { Cell::new(13) };
}

struct Guard;

impl Drop for Guard {
    fn drop(&mut self) {
        #[cfg(shared_tls)]
        unsafe {
            tick_rust();
        }
        DROPS.set(DROPS.get() + 1);
    }
}

#[cfg(shared_tls)]
unsafe extern "C" {
    fn tick_rust();
}

unsafe extern "C-unwind" {
    fn cpp_leaf(fail: i32) -> i32;
    fn cpp_bridge(fail: i32) -> i32;
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn rust_bridge(fail: i32) -> i32 {
    let _guard = Guard;
    unsafe { cpp_leaf(fail) + 1 }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn rust_leaf(fail: i32) -> i32 {
    let _guard = Guard;
    if fail != 0 {
        panic::resume_unwind(Box::new(42u32));
    }
    20
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn catch_rust(fail: i32) -> i32 {
    match panic::catch_unwind(|| unsafe { cpp_bridge(fail) }) {
        Ok(n) => n,
        Err(e) if e.downcast_ref::<u32>() == Some(&42) => 42,
        Err(_) => -1,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_drops() -> i32 {
    DROPS.get()
}
