//! Exercise the private wide pointer on a free function and a method.
#![deny(unsafe_op_in_unsafe_fn)]

#[inline(always)]
unsafe fn split<T>(input: *const [T]) -> (*const T, usize) {
    let count = unsafe { (&*input).len() };
    (input as *const T, count)
}

#[inline(never)]
pub fn parts(input: &[u16]) -> (*const u16, usize) {
    unsafe { split(input as *const [u16]) }
}

struct Target<'a, T>(&'a mut [T]);

impl<T: Copy> Target<'_, T> {
    #[inline(always)]
    unsafe fn append(&mut self, input: *const [T]) -> usize {
        let n = unsafe { (&*input).len() };
        assert!(n <= self.0.len());
        unsafe { core::ptr::copy_nonoverlapping(input as *const T, self.0.as_mut_ptr(), n) };
        n
    }
}

pub fn copy<T: Copy>(input: &[T], output: &mut [T]) -> usize {
    unsafe { Target(output).append(input as _) }
}
