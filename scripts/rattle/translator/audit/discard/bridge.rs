use std::ffi::c_void;
use std::ptr::NonNull;

#[link(name = "host")]
unsafe extern "C" {
    fn files_new(mode: usize) -> *mut c_void;
    fn files_drop(inputs: *mut c_void);
    fn files_get(inputs: *const c_void, i: usize) -> *const u8;
    fn files_len(inputs: *const c_void, i: usize) -> usize;
    fn files_submit(inputs: *const c_void, p: *const usize, n: usize, workers: usize) -> bool;
}

pub struct Inputs(NonNull<c_void>);
pub fn open(mode: usize) -> Inputs {
    // SAFETY: On return, the caller owns the sole handle.
    Inputs(NonNull::new(unsafe { files_new(mode) }).unwrap())
}
impl Drop for Inputs {
    fn drop(&mut self) {
        // SAFETY: Exclusive handle, no outstanding borrows.
        unsafe { files_drop(self.0.as_ptr()) }
    }
}
pub fn file(inputs: &Inputs, i: usize) -> &[u8] {
    let p = inputs.0.as_ptr();
    // SAFETY: The host bounds checks i. The file stays immutable
    // and its mapping stays live for the entire borrow.
    unsafe { std::slice::from_raw_parts(files_get(p, i), files_len(p, i)) }
}
pub fn submit(inputs: &Inputs, chunks: &[[usize; 2]], workers: usize) -> bool {
    // SAFETY: The host checks the word count and all ranges. Its
    // synchronous workers join before the shared borrows expire.
    unsafe { files_submit(inputs.0.as_ptr(), chunks.as_ptr().cast(), chunks.len() * 2, workers) }
}
