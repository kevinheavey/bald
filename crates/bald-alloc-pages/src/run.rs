//! Once large pages fail or prove too slow, one ordinary reservation in the
//! bump allocator's sparse window, from which its later chunks come: within
//! it the prefault helper faults chunks in ahead of the carves, as without
//! large pages. Separate ordinary chunk reservations could not be faulted in
//! ahead, and each worker faulted its own pages: a Clang link whose large
//! pages stopped after 0.5 GB took 1.08 s against 0.94 s with no large pages
//! at all (medians of 9 beside a parallel build).

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

static START: AtomicUsize = AtomicUsize::new(0);
/// Published last; 0 until the run is reserved.
static END: AtomicUsize = AtomicUsize::new(0);

/// The run's start, or 0 before it is reserved.
pub fn start() -> usize {
    START.load(Ordering::Relaxed)
}

/// Whether `size` bytes at `base` lie within the run.
#[inline]
pub fn contains(base: usize, size: usize) -> bool {
    let end = END.load(Ordering::Acquire);
    base >= START.load(Ordering::Relaxed) && base + size <= end
}

/// Commit the window chunk of `chunk` bytes at `base` that the carve at
/// `top` just claimed: with large pages while they last, then ordinary pages,
/// in the run once there is one. Null if a foreign mapping holds it.
pub fn commit_sparse(
    base: usize,
    chunk: usize,
    top: &'static AtomicUsize,
    window: (usize, usize),
    minimum: usize,
) -> *mut std::ffi::c_void {
    use windows_sys::Win32::Foundation::{ERROR_INVALID_ADDRESS, GetLastError};
    static LARGE_FAILED: AtomicBool = AtomicBool::new(false);
    if contains(base, chunk) {
        return crate::prefault::commit(base, chunk, false, top, &END);
    }
    if !LARGE_FAILED.load(Ordering::Relaxed) {
        let address = crate::allocate_large_pages(base, chunk);
        if !address.is_null() {
            return address;
        }
        // A foreign mapping can occupy an unclaimed hole. Do not touch it or
        // confuse its address collision with large-page exhaustion.
        let error = unsafe { GetLastError() };
        if error == ERROR_INVALID_ADDRESS {
            // Or the run, reserved since this chunk was claimed.
            return if contains(base, chunk) { commit_sparse(base, chunk, top, window, minimum) } else { address };
        }
        // Held up behind another request: ordinary pages this once.
        if !crate::busy(error) {
            LARGE_FAILED.store(true, Ordering::Relaxed);
            reserve(window.0, window.1, top, chunk, minimum);
        }
    }
    let address = crate::prefault::commit(base, chunk, true, top, &END);
    if address.is_null() && contains(base, chunk) { commit_sparse(base, chunk, top, window, minimum) } else { address }
}

/// Reserve the run in `window_base..window_end` above the carves so far,
/// keeping `chunk` steps from the window's base, then move `top` to it. Once
/// per process; a run shorter than `minimum` is not worth having.
#[cold]
fn reserve(window_base: usize, window_end: usize, top: &AtomicUsize, chunk: usize, minimum: usize) {
    use windows_sys::Win32::System::Memory::{MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};
    static TRIED: AtomicBool = AtomicBool::new(false);
    if TRIED.swap(true, Ordering::Relaxed) {
        return;
    }
    // Leave room for carves already claimed past the top.
    let start = window_base + (top.load(Ordering::Relaxed) + 16 * chunk - window_base).next_multiple_of(chunk);
    let mut size = window_end.saturating_sub(start) / chunk * chunk;
    while size >= minimum {
        // SAFETY: reserves free address space only; a foreign mapping in the
        // range fails the call, and then a shorter run is tried.
        if !unsafe { VirtualAlloc(start as *const _, size, MEM_RESERVE, PAGE_READWRITE) }.is_null() {
            START.store(start, Ordering::Relaxed);
            END.store(start + size, Ordering::Release);
            let mut current = top.load(Ordering::Relaxed);
            while current < start {
                match top.compare_exchange_weak(current, start, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(now) => current = now,
                }
            }
            return;
        }
        size = size / 2 / chunk * chunk;
    }
}
