//! Move a global vector's allocation to its caller. Rust selects the
//! inherent method. Rattle has into_parts, returning NonNull instead.
pub trait VecParts<T> {
    fn into_raw_parts(self) -> (*mut T, usize, usize);
}

impl<T> VecParts<T> for ::std::vec::Vec<T> {
    #[inline(always)]
    #[allow(unused_unsafe)]
    fn into_raw_parts(self) -> (*mut T, usize, usize) {
        // SAFETY: Rattle requires accounting for linear elements. This
        // Rust-dialect vector contains droppable values. Transfer the
        // entire buffer once, including the exact spare capacity.
        let (base, len, capacity) = unsafe { self.into_parts() };
        (base.as_ptr(), len, capacity)
    }
}
