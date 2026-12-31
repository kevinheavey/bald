#![forbid(unsafe_code)]

use std::panic::resume_unwind as propagate;
use std::thread::{self, Builder, JoinHandle};

pub fn with_stack<T: Send, const SIZE: usize>(work: impl FnOnce() -> T + Send) -> std::io::Result<T> {
    thread::scope(|scope| {
        let task = Builder::new().stack_size(SIZE).spawn_scoped(scope, work)?;
        Ok(task.join().unwrap_or_else(|error| propagate(error)))
    })
}

pub fn collect<T>(task: JoinHandle<T>) -> T {
    task.join().unwrap_or_else(|failure| std::panic::resume_unwind(failure))
}

#[test]
fn borrow_and_collect() {
    let mut seen = 5u32;
    let result = with_stack::<_, 2097152>(|| {
        seen += 2;
        seen
    })
    .unwrap();
    assert_eq!(seen, 7);
    assert_eq!(result, 7);
    let child = thread::spawn(|| 42u64);
    assert_eq!(collect(child), 42);
}

#[test]
#[should_panic(expected = "join child failed")]
fn panicking_child() {
    let _ = with_stack::<(), 2097152>(|| panic!("join child failed"));
}
