//! Exercise a GlobalAlloc directly while retaining each allocation's exact layout.
use std::alloc::{GlobalAlloc, Layout};
use std::ptr::NonNull;

pub struct Block<A: GlobalAlloc + 'static> {
    allocator: &'static A,
    ptr: NonNull<u8>,
    layout: Layout,
    initialized: usize,
}

// SAFETY: a block uniquely owns its bytes. GlobalAlloc permits cross-thread
// frees, and a shared reference to a Sync allocator can move with the block.
unsafe impl<A: GlobalAlloc + Sync> Send for Block<A> {}

impl<A: GlobalAlloc> Block<A> {
    pub fn new(allocator: &'static A, layout: Layout) -> Self {
        assert_ne!(layout.size(), 0);
        // SAFETY: the layout is nonempty.
        let ptr = unsafe { allocator.alloc(layout) };
        Self { allocator, ptr: NonNull::new(ptr).expect("allocation failed"), layout, initialized: 0 }
    }

    pub fn zeroed(allocator: &'static A, layout: Layout) -> Self {
        assert_ne!(layout.size(), 0);
        // SAFETY: the layout is nonempty and alloc_zeroed initializes it all.
        let ptr = unsafe { allocator.alloc_zeroed(layout) };
        Self { allocator, ptr: NonNull::new(ptr).expect("allocation failed"), layout, initialized: layout.size() }
    }

    pub fn as_ptr(&self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    pub fn layout(&self) -> Layout {
        self.layout
    }

    pub fn fill(&mut self, byte: u8) {
        // SAFETY: the entire live allocation is exclusively writable.
        unsafe { self.as_ptr().write_bytes(byte, self.layout.size()) };
        self.initialized = self.layout.size();
    }

    pub fn prefix(&self, len: usize) -> &[u8] {
        assert!(len <= self.initialized);
        // SAFETY: only the initialized prefix is borrowed, until the next mutation.
        unsafe { std::slice::from_raw_parts(self.as_ptr(), len) }
    }

    pub fn resize(&mut self, size: usize) {
        assert_ne!(size, 0);
        let next = Layout::from_size_align(size, self.layout.align()).unwrap();
        // SAFETY: the old layout is exact and the new nonzero size fits the
        // same alignment. On failure the old allocation remains ours.
        let ptr = unsafe { self.allocator.realloc(self.as_ptr(), self.layout, size) };
        self.ptr = NonNull::new(ptr).expect("reallocation failed");
        self.layout = next;
        self.initialized = self.initialized.min(size);
    }
}

impl<A: GlobalAlloc> Drop for Block<A> {
    fn drop(&mut self) {
        // SAFETY: this is the unique owner of the current pointer and layout.
        unsafe { self.allocator.dealloc(self.as_ptr(), self.layout) };
    }
}

#[test]
#[should_panic(expected = "len <= self.initialized")]
fn fresh_bytes_are_not_readable_before_fill() {
    let block = Block::new(&std::alloc::System, Layout::new::<u64>());
    block.prefix(1);
}

#[test]
#[should_panic(expected = "len <= self.initialized")]
fn regrowth_does_not_restore_the_truncated_prefix() {
    let mut block = Block::zeroed(&std::alloc::System, Layout::new::<u64>());
    block.resize(4);
    block.resize(8);
    assert_eq!(block.prefix(4), &[0; 4]);
    block.prefix(5);
}
