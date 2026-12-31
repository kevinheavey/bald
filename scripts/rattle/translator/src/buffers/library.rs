//! Slice conversions shared by generated crates. Both compilers use
//! this implementation. Keep the unsafe boundary out of safe callers.
#![no_std]
extern crate alloc;

use alloc::boxed::Box;
use core::cell::Cell;

/// Reborrow every element for interior mutation for the same lifetime.
#[inline(always)]
pub fn view<T>(values: &mut [T]) -> &[Cell<T>] {
    let len = values.len();
    // Rust guarantees the representation of Cell. Rattle's core also
    // retypes the starting pointer in its private slice::as_cells. These
    // checks must disappear at specialization, even for zero-size T.
    assert!(core::mem::size_of::<Cell<T>>() == core::mem::size_of::<T>());
    assert!(core::mem::align_of::<Cell<T>>() == core::mem::align_of::<T>());
    // SAFETY: Exclusive access to initialized T covers the entire extent.
    // Cell has the layout and valid values of T. No T reference escapes,
    // and overlapping reads and writes go through the cells.
    unsafe { core::slice::from_raw_parts(values.as_mut_ptr().cast::<Cell<T>>(), len) }
}

pub trait ToArray<T, const N: usize>: Sized {
    fn __rt_arr(self) -> Result<Box<[T; N]>, Self>;
}

impl<T, const N: usize> ToArray<T, N> for Box<[T]> {
    #[inline(always)]
    #[expect(unused_unsafe, reason = "Rattle requires unsafe for Vec::into_parts")]
    fn __rt_arr(self) -> Result<Box<[T; N]>, Self> {
        if self.len() != N {
            return Err(self);
        }
        // SAFETY: A Global boxed slice owns exactly the layout of [T; N]
        // after the length check. The temporary Vec keeps that allocation.
        // Hand off the pointer exactly once without reading or dropping T.
        let p = unsafe { self.into_vec().into_parts() }.0.as_ptr().cast::<[T; N]>();
        Ok(unsafe { Box::from_raw(p) })
    }
}
