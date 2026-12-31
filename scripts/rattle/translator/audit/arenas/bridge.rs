use std::ffi::c_void;
use std::ptr::NonNull;

#[link(name = "host")]
unsafe extern "C" {
    fn arenas_new(workers: usize) -> *mut c_void;
    fn arenas_fill(ptr: *mut c_void, seed: u8);
    fn arenas_page(ptr: *const c_void, index: usize) -> *const u8;
    fn arenas_free(ptr: *mut c_void);
}

pub struct Pool(NonNull<c_void>);
pub fn create(workers: usize) -> Pool {
    // SAFETY: the host returns a fresh, exclusively owned pool.
    Pool(NonNull::new(unsafe { arenas_new(workers) }).unwrap())
}
pub fn fill(pool: &mut Pool, seed: u8) {
    // SAFETY: exclusive access excludes all previous views.
    unsafe { arenas_fill(pool.0.as_ptr(), seed) }
}
pub fn page(pool: &Pool, index: usize) -> &[u8] {
    // SAFETY: host checks the index and initializes this entire mapping.
    // Its owner is immutably borrowed throughout the returned lifetime.
    unsafe { std::slice::from_raw_parts(arenas_page(pool.0.as_ptr(), index), 2 << 20) }
}
impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: the unique handle cannot be copied or released separately.
        unsafe { arenas_free(self.0.as_ptr()) }
    }
}
