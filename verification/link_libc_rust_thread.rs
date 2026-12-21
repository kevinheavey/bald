//! Rust owns thread creation, the unwind boundary and thread-exit cleanup.
//! Count the destructors and their final TLS values in one atomic word.

use std::cell::Cell;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::{panic, thread};

static DESTRUCTORS: AtomicU32 = AtomicU32::new(0);

struct Local(Cell<u32>);

impl Drop for Local {
    fn drop(&mut self) {
        DESTRUCTORS.fetch_add(0x100 + self.0.get(), SeqCst);
    }
}

thread_local! {
    static VALUE: Local = const { Local(Cell::new(23)) };
}

struct Guard;

impl Drop for Guard {
    fn drop(&mut self) {
        VALUE.with(|v| v.0.set(v.0.get() + 1));
    }
}

fn worker(fail: bool) -> u32 {
    let _g = Guard;
    let n = VALUE.with(|v| v.0.replace(if fail { 12 } else { 20 }));
    if fail {
        panic::resume_unwind(Box::new(n));
    }
    n
}

fn pair(a: thread::Result<u32>, b: thread::Result<u32>) -> bool {
    matches!(a, Ok(23)) && matches!(b, Err(e) if e.downcast_ref::<u32>() == Some(&23))
}

fn main() -> std::process::ExitCode {
    let a = thread::spawn(|| worker(false));
    let b = thread::spawn(|| worker(true));
    if !pair(a.join(), b.join()) || DESTRUCTORS.load(SeqCst) != 0x222 {
        return std::process::ExitCode::from(1);
    }
    let flags = [true, false];
    let ok = thread::scope(|scope| {
        let b = scope.spawn(|| worker(flags[0]));
        let a = scope.spawn(|| worker(flags[1]));
        pair(a.join(), b.join())
    });
    let done = ok && DESTRUCTORS.load(SeqCst) == 0x444 && VALUE.with(|v| v.0.get()) == 23;
    std::process::ExitCode::from(if done { 42 } else { 2 })
}
