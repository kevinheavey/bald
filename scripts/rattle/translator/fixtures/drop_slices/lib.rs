#![deny(unused_imports)]
use std::ptr;

// The caller transfers a unique initialized prefix and retains its storage.
pub unsafe fn release<T>(start: *mut T, len: usize) {
    unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(start, len)) };
}

pub unsafe fn disarm<'data, T>(slot: &mut &'data mut [T]) {
    let wide: *mut [T] = core::mem::take::<&'data mut [T]>(slot);
    unsafe { ptr::drop_in_place::<[T]>(wide) };
}

pub unsafe fn remainder<'data, T>(it: &mut core::slice::IterMut<'data, T>) {
    let wide: *mut [T] = core::mem::replace(it, [].iter_mut()).into_slice();
    unsafe { ptr::drop_in_place::<[T]>(wide) };
}
