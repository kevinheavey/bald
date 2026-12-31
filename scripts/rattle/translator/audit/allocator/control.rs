//! Rust producer with the same four host calls as the Rattle producer.
use std::alloc::{GlobalAlloc, Layout};

unsafe extern "C" {
    fn bald_allocate(size: usize, align: usize) -> *mut u8;
    fn bald_zeroed(size: usize, align: usize) -> *mut u8;
    fn bald_resize(block: *mut u8, size: usize, new_size: usize, align: usize) -> *mut u8;
    fn bald_free(block: *mut u8, size: usize, align: usize);
}

struct Host;

#[global_allocator]
static HOST: Host = Host;

// SAFETY: forward the same nonzero layouts to the allocator in the
// executable. It outlives the library and accepts cross-thread releases.
unsafe impl GlobalAlloc for Host {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { bald_allocate(layout.size(), layout.align()) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { bald_zeroed(layout.size(), layout.align()) }
    }
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        unsafe { bald_resize(block, layout.size(), new_size, layout.align()) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        unsafe { bald_free(block, layout.size(), layout.align()) }
    }
}
