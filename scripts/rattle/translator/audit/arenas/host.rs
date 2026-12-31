//! Cargo side of the mixed-toolchain test. Only the opaque handle and
//! byte pointers cross the C ABI. No Rust data layout crosses it.
use bald_memory_advice::reservation::{ARENA_ALIGNMENT as PAGE, Reservation};
use bald_par::Par;
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::thread::ThreadId;

pub struct Pool {
    pool: ThreadPool,
    pages: Vec<(ThreadId, Reservation)>,
}

#[unsafe(no_mangle)]
pub extern "C" fn arenas_new(workers: usize) -> *mut Pool {
    assert!((1..=4).contains(&workers));
    assert_eq!(PAGE, 2 << 20);
    let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
    Box::into_raw(Box::new(Pool { pool, pages: Vec::new() }))
}

/// # Safety
/// The handle is live and uniquely borrowed. No previous views are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn arenas_fill(ptr: *mut Pool, seed: u8) {
    let owner = unsafe { &mut *ptr };
    let pages = Par::broadcast(&owner.pool, |_, worker| {
        let idx = worker.index();
        let region = Reservation::anonymous_noreserve(2 * PAGE).unwrap().trim_for_arena().unwrap();
        let start = region.address();
        assert!(!start.is_null());
        assert_eq!(start.addr() % PAGE, 0);
        assert_eq!(region.size(), PAGE);
        // SAFETY: fresh private writable mapping. Initialize the full
        // range before publishing it, including the first and last bytes.
        unsafe { start.write_bytes(seed.wrapping_add(idx as u8), PAGE) };
        (std::thread::current().id(), region)
    });
    assert_eq!(pages.len(), owner.pool.current_num_threads());
    for (i, (id, page)) in pages.iter().enumerate() {
        assert!(pages[..i].iter().all(|(other, _)| other != id));
        if !owner.pages.is_empty() {
            assert_eq!(owner.pages[i].0, *id);
        }
        eprintln!("arena {i} {:p}", page.address());
    }
    owner.pages = pages;
}

/// # Safety
/// Returned bytes are immutable until the next fill or destruction.
/// Caller holds the pool live and excludes those operations for the borrow.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn arenas_page(ptr: *const Pool, index: usize) -> *const u8 {
    let owner = unsafe { &*ptr };
    owner.pages[index].1.address()
}

/// # Safety
/// Transfer a live handle exactly once, with no outstanding borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn arenas_free(ptr: *mut Pool) {
    drop(unsafe { Box::from_raw(ptr) });
}
