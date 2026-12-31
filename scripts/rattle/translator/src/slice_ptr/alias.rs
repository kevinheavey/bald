#![no_std]
use core::ptr::NonNull;
pub type Slice<T> = NonNull<[T]>;
#[inline(always)]
pub const fn parts<T>(data: NonNull<T>, len: usize) -> Slice<T> {
    NonNull::slice_from_raw_parts(data, len)
}
#[inline(always)]
pub const unsafe fn raw<T>(data: *mut T, len: usize) -> Slice<T> {
    unsafe { NonNull::new_unchecked(core::ptr::slice_from_raw_parts_mut(data, len)) }
}
#[inline(always)]
pub const fn data<T>(slice: Slice<T>) -> *mut T {
    slice.as_ptr().cast::<T>()
}

#[inline(always)]
pub fn shared<T>(s: &[T]) -> Slice<T> {
    Slice::from(s)
}

#[inline(always)]
pub fn unique<T>(s: &mut [T]) -> Slice<T> {
    Slice::from(s)
}
