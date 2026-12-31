//! Shared and exclusive views over initialized slice storage.
pub trait InitializedSlice<T> {
    /// # Safety
    /// Every element must contain a valid initialized T.
    unsafe fn assume_init_ref(&self) -> &[T];
    /// # Safety
    /// Every element must contain a valid initialized T.
    unsafe fn assume_init_mut(&mut self) -> &mut [T];
}

impl<T> InitializedSlice<T> for [::core::mem::MaybeUninit<T>] {
    #[inline(always)]
    unsafe fn assume_init_ref(&self) -> &[T] {
        // SAFETY: the caller guarantees every element is initialized.
        // MaybeUninit<T> has T's size and alignment. Keep this borrow.
        unsafe { ::core::slice::from_raw_parts(self.as_ptr().cast::<T>(), self.len()) }
    }

    #[inline(always)]
    unsafe fn assume_init_mut(&mut self) -> &mut [T] {
        // SAFETY: the caller guarantees every element is initialized.
        // Reborrow exactly the same storage for the same lifetime.
        unsafe { ::core::slice::from_raw_parts_mut(self.as_mut_ptr().cast::<T>(), self.len()) }
    }
}
