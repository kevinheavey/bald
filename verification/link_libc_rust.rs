#![cfg_attr(c_entry, no_main)]

use std::cell::Cell;
use std::panic;

thread_local! {
    static CLEANED: Cell<i32> = const { Cell::new(41) };
}

struct Guard;

impl Drop for Guard {
    fn drop(&mut self) {
        CLEANED.set(CLEANED.get() + 1);
    }
}

#[inline(never)]
fn run(n: i32) -> i32 {
    let _guard = Guard;
    if n != 1 {
        #[cfg(report)]
        panic!("expected panic");
        #[cfg(not(report))]
        panic::resume_unwind(Box::new(()));
    }
    15
}

#[inline(always)]
fn exercise(argc: i32) -> i32 {
    match panic::catch_unwind(|| run(argc)) {
        Ok(n) => n + CLEANED.get(),
        Err(e) => {
            drop(e);
            CLEANED.get()
        }
    }
}

#[cfg(c_entry)]
#[unsafe(no_mangle)]
pub extern "C-unwind" fn main(argc: i32, _argv: *const *const u8) -> i32 {
    exercise(argc)
}

#[cfg(not(c_entry))]
fn main() -> std::process::ExitCode {
    let argc = std::env::args_os().len() as i32;
    std::process::ExitCode::from(exercise(argc) as u8)
}
