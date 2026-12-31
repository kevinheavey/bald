// Transparent layout is required. This is a language probe, not an atomic cell.
use core::cell::UnsafeCell;
use core::mem::{ManuallyDrop, MaybeUninit, transmute_copy};

#[repr(transparent)]
pub struct Slot<T>(UnsafeCell<MaybeUninit<T>>);
impl<T> Slot<T> {
    pub const fn new(value: T) -> Self {
        Self(UnsafeCell::new(MaybeUninit::new(value)))
    }
    pub const fn take(self) -> T {
        let slot = ManuallyDrop::new(self);
        // SAFETY: the only constructor initializes the payload. The transparent
        // wrappers have T's size and alignment. Consuming self excludes aliases
        // and ManuallyDrop prevents the original from dropping the value.
        unsafe { transmute_copy(&slot) }
    }
}
impl<T> Drop for Slot<T> {
    fn drop(&mut self) {
        // SAFETY: a live Slot has an initialized payload and unique access.
        unsafe { self.0.get_mut().assume_init_drop() }
    }
}
const ANSWER: u64 = Slot::new(42).take();

#[test]
fn move_once() {
    assert_eq!(ANSWER, 42);
    let s = Slot::new(String::from("owned")).take();
    assert_eq!(s.as_str(), "owned");
}
