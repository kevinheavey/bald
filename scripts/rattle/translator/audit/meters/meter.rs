//! Diagnostic executable only. The regular benchmarks have no counters.
use bald_bumpalloc::Bump;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

pub struct Meter;
static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);
static ZEROED: AtomicUsize = AtomicUsize::new(0);
static RESIZES: AtomicUsize = AtomicUsize::new(0);
static RELEASES: AtomicUsize = AtomicUsize::new(0);
static REQUESTED: AtomicUsize = AtomicUsize::new(0);
static RELEASED: AtomicUsize = AtomicUsize::new(0);
static FAILED: AtomicUsize = AtomicUsize::new(0);
static PRODUCER: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];

pub fn from_producer(kind: usize) {
    PRODUCER[kind].fetch_add(1, Relaxed);
}

fn record(result: *mut u8, size: usize) -> *mut u8 {
    REQUESTED.fetch_add(size, Relaxed);
    if result.is_null() {
        FAILED.fetch_add(1, Relaxed);
    }
    result
}

// SAFETY: forward every operation and its layout unchanged to the same Bump.
// The counters require no allocations, synchronization with the client or I/O.
unsafe impl GlobalAlloc for Meter {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Relaxed);
        // SAFETY: original caller's allocation contract.
        record(unsafe { Bump.alloc(layout) }, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ZEROED.fetch_add(1, Relaxed);
        // SAFETY: original caller's allocation contract.
        record(unsafe { Bump.alloc_zeroed(layout) }, layout.size())
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        RESIZES.fetch_add(1, Relaxed);
        // SAFETY: the old allocation came from Bump, same size and alignment.
        let result = unsafe { Bump.realloc(ptr, layout, new_size) };
        if !result.is_null() {
            RELEASED.fetch_add(layout.size(), Relaxed);
        }
        record(result, new_size)
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        RELEASES.fetch_add(1, Relaxed);
        RELEASED.fetch_add(layout.size(), Relaxed);
        // SAFETY: same allocator, pointer and layout as the original call.
        unsafe { Bump.dealloc(ptr, layout) }
    }
}

pub fn report() {
    let counts = [
        ALLOCATIONS.load(Relaxed),
        ZEROED.load(Relaxed),
        RESIZES.load(Relaxed),
        RELEASES.load(Relaxed),
        REQUESTED.load(Relaxed),
        RELEASED.load(Relaxed),
        FAILED.load(Relaxed),
    ];
    let imported = PRODUCER.each_ref().map(|v| v.load(Relaxed));
    eprintln!("BALD_ALLOCATIONS {counts:?} {imported:?}");
}

// Same native dispatcher as bald-lib's in-process route. Its typed ElfOptions
// cannot request packed relative relocations. Preserve the exact CLI flags.
pub fn embedded() -> bool {
    let Some(times) = std::env::var_os("BALD_AUDIT_EMBEDDED") else {
        return false;
    };
    let times = times.to_str().unwrap().parse::<std::num::NonZeroUsize>().unwrap();
    let args: Vec<_> = std::env::args().skip(1).collect();
    let argv: Vec<_> = args.iter().map(String::as_str).collect();
    for _ in 0..times.get() {
        let invocation = bald_native_types::Invocation::embedded();
        match bald_native_dispatch::link(&argv, invocation) {
            Ok(completion) => assert!(completion.quick_exit.is_none()),
            Err(e) => {
                e.report();
                std::process::exit(1)
            }
        }
        report();
    }
    true
}
