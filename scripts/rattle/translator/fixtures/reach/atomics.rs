use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

pub fn swap(word: &AtomicUsize, value: usize) -> usize {
    word.swap(value, Ordering::AcqRel)
}

pub fn load<T>(ptr: &AtomicPtr<T>) -> *mut T {
    ptr.load(Ordering::Acquire)
}
