//! Test-only allocators. Use one global allocator per test or benchmark binary.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

pub mod block;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Counts {
    pub allocations: usize,
    pub reallocations: usize,
    pub deallocations: usize,
    pub bytes: usize,
}

thread_local! {
    static LOCAL: Cell<Option<Counts>> = const { Cell::new(None) };
}

#[inline]
fn record(update: impl FnOnce(&mut Counts)) {
    let _ = LOCAL.try_with(|cell| {
        if let Some(mut counts) = cell.get() {
            update(&mut counts);
            cell.set(Some(counts));
        }
    });
}

/// Thread-local measurements include frees. Standalone process measurements
/// include requests from worker threads and skip instrumentation on free.
#[derive(Default)]
pub struct Requests<const THREAD_LOCAL: bool> {
    active: AtomicBool,
    allocations: AtomicUsize,
    reallocations: AtomicUsize,
    requested: AtomicUsize,
}

impl<const MODE: bool> Requests<MODE> {
    pub const fn new() -> Self {
        Self {
            active: AtomicBool::new(false),
            allocations: AtomicUsize::new(0),
            reallocations: AtomicUsize::new(0),
            requested: AtomicUsize::new(0),
        }
    }
}

impl Requests<true> {
    pub fn count<T>(&self, make: impl FnOnce() -> T) -> (T, Counts) {
        LOCAL.set(Some(Counts::default()));
        let value = make();
        (value, LOCAL.take().unwrap())
    }
}

impl Requests<false> {
    /// Only one measurement can run at a time in a standalone harness.
    pub fn count<T>(&self, make: impl FnOnce() -> T) -> (T, Counts) {
        self.allocations.store(0, Relaxed);
        self.reallocations.store(0, Relaxed);
        self.requested.store(0, Relaxed);
        self.active.store(true, Relaxed);
        let value = make();
        self.active.store(false, Relaxed);
        (
            value,
            Counts {
                allocations: self.allocations.load(Relaxed),
                reallocations: self.reallocations.load(Relaxed),
                bytes: self.requested.load(Relaxed),
                ..Counts::default()
            },
        )
    }
}

impl<const LOCAL_ONLY: bool> Requests<LOCAL_ONLY> {
    #[inline]
    fn request(&self, size: usize, resize: bool) {
        if LOCAL_ONLY {
            record(|counts| {
                let calls = if resize { &mut counts.reallocations } else { &mut counts.allocations };
                *calls = calls.wrapping_add(1);
                counts.bytes = counts.bytes.wrapping_add(size);
            });
        } else if self.active.load(Relaxed) {
            let calls = if resize { &self.reallocations } else { &self.allocations };
            calls.fetch_add(1, Relaxed);
            self.requested.fetch_add(size, Relaxed);
        }
    }
}

// SAFETY: all operations delegate unchanged to System. Accounting uses
// only atomics or non-allocating TLS with wrapping arithmetic.
unsafe impl<const LOCAL_ONLY: bool> GlobalAlloc for Requests<LOCAL_ONLY> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        self.request(layout.size(), false);
        // SAFETY: the caller supplies a valid allocation layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        self.request(layout.size(), false);
        // SAFETY: the caller supplies a valid allocation layout.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if LOCAL_ONLY {
            record(|c| c.deallocations = c.deallocations.wrapping_add(1));
        }
        // SAFETY: the caller supplies the original System pointer and layout.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        self.request(size, true);
        // SAFETY: the caller supplies a live System allocation and valid new size.
        unsafe { System.realloc(ptr, layout, size) }
    }
}

/// Count calls only. The continuous benchmark uses one counter for both
/// operations. The standalone test measures them separately in a window.
#[derive(Default)]
pub struct Calls<const CONTINUOUS: bool> {
    active: AtomicBool,
    calls: AtomicUsize,
    resizes: AtomicUsize,
}

impl<const MODE: bool> Calls<MODE> {
    pub const fn new() -> Self {
        Self { active: AtomicBool::new(false), calls: AtomicUsize::new(0), resizes: AtomicUsize::new(0) }
    }
}

impl Calls<true> {
    pub fn total(&self) -> usize {
        self.calls.load(Relaxed)
    }
}

impl Calls<false> {
    pub fn count(&self, f: impl FnOnce()) -> (usize, usize) {
        self.calls.store(0, Relaxed);
        self.resizes.store(0, Relaxed);
        self.active.store(true, Relaxed);
        f();
        self.active.store(false, Relaxed);
        (self.calls.load(Relaxed), self.resizes.load(Relaxed))
    }
}

// SAFETY: only atomic counters are touched before delegating unchanged
// to System. Keep GlobalAlloc's default alloc_zeroed through alloc.
unsafe impl<const CONTINUOUS: bool> GlobalAlloc for Calls<CONTINUOUS> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if CONTINUOUS || self.active.load(Relaxed) {
            self.calls.fetch_add(1, Relaxed);
        }
        // SAFETY: the caller supplies a valid allocation layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller supplies the original System pointer and layout.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if CONTINUOUS || self.active.load(Relaxed) {
            let counter = if CONTINUOUS { &self.calls } else { &self.resizes };
            counter.fetch_add(1, Relaxed);
        }
        // SAFETY: the caller supplies a live System allocation and valid new size.
        unsafe { System.realloc(ptr, layout, size) }
    }
}
