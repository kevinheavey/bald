// The data allocation is still a zeroed vector converted to a boxed
// slice. The original conversion checks the length while taking ownership.
// Keep the length in this private projection and check it on each borrow.
use alloc::boxed::Box;
use core::ops::{Deref, DerefMut};

#[derive(Clone)]
pub(crate) struct Fixed<T, const N: usize>(Box<[T]>);

impl<T, const N: usize> Fixed<T, N> {
    pub(super) fn new(data: Box<[T]>) -> Self {
        assert_eq!(data.len(), N);
        Self(data)
    }
}

impl<T, const N: usize> Deref for Fixed<T, N> {
    type Target = [T; N];

    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        self.0.as_array().unwrap()
    }
}

impl<T, const N: usize> DerefMut for Fixed<T, N> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0.as_mut_array().unwrap()
    }
}
