//! Compile the caller and callee as distinct crates. A C frame separates
//! the two Rust cleanups when the callee unwinds.

use std::{cell::Cell, panic};

thread_local! {
    static COUNT: Cell<i32> = const { Cell::new(if cfg!(callee) { 25 } else { 11 }) };
}

struct Guard(i32);

impl Drop for Guard {
    fn drop(&mut self) {
        COUNT.set(COUNT.get() + self.0);
    }
}

#[cfg(callee)]
#[unsafe(no_mangle)]
pub extern "C-unwind" fn reader() -> i32 {
    COUNT.get()
}

#[cfg(callee)]
#[unsafe(no_mangle)]
pub extern "C-unwind" fn fallible(n: i32) -> i32 {
    let _inner = Guard(3);
    match n {
        1 => 15,
        2 => panic::resume_unwind(Box::new(123u32)),
        _ => panic!("Rust panic through C"),
    }
}

#[cfg(not(callee))]
unsafe extern "C-unwind" {
    fn relay(n: i32) -> i32;
    fn reader() -> i32;
}

#[cfg(not(callee))]
fn main() -> std::process::ExitCode {
    let n = std::env::args_os().len() as i32;
    let caught = panic::catch_unwind(|| {
        let _outer = Guard(2);
        unsafe { relay(n) }
    });
    let result = match caught {
        Ok(k) => k,
        Err(e) if e.downcast_ref::<u32>() == Some(&123) => 1,
        Err(e) if e.downcast_ref::<&str>() == Some(&"Rust panic through C") => 3,
        Err(_) => 9,
    };
    std::process::ExitCode::from((result + COUNT.get() + unsafe { reader() }) as u8)
}
