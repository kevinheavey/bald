//! A library crate with generics, statics and native code behind it.
use std::sync::atomic::{AtomicU32, Ordering};
unsafe extern "C" {
    fn native(n: i32, f: extern "C" fn(i32) -> i32) -> i32;
}
static CALLS: AtomicU32 = AtomicU32::new(0);
extern "C" fn callback(n: i32) -> i32 {
    CALLS.fetch_add(1, Ordering::Relaxed);
    n * 3
}
pub fn call(n: i32) -> i32 {
    unsafe { native(n, callback) }
}
pub fn calls() -> u32 {
    CALLS.load(Ordering::Relaxed)
}
pub fn largest<T: PartialOrd + Copy>(items: &[T]) -> Option<T> {
    items.iter().copied().reduce(|a, b| if b > a { b } else { a })
}
#[macro_export]
macro_rules! shout {
    ($e:expr) => {
        println!("{}!", $e.to_string().to_uppercase())
    };
}
