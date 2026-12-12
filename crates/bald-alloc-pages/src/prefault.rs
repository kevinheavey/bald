//! Windows without large pages: fault the bump allocator's next chunks in
//! on a helper thread, ahead of the workers that will carve them.
//!
//! A fresh 4 KiB page costs a fault on first touch, and a process's faults
//! contend in the memory manager: 48 threads faulting at once took about
//! 3.5 µs a page to one thread's 0.34, and throughput stopped growing past
//! four. The magazines take most of a link's private memory (3.2 GiB of
//! Clang's), so once a link has carved [`START`], one helper faults the
//! region above the allocator's top in order, keeping a lead of half what
//! the link has used so far (up to [`LEAD_MAX`]), and workers find
//! those pages resident. Without large pages, on top of `reuse`, this took
//! Blender's link from 1.57 to 1.45 s and Clang's from 0.90 to 0.86 s with a
//! 512 MiB lead; 256 MiB timed the same within noise and peaked 160-280 MiB
//! lower. Links under [`START`] (SQLite, curl, CPython, ripgrep) were 11-15%
//! slower with the helper.
//!
//! The helper never touches memory itself: a worker may already be writing
//! a chunk the helper is about to read. ReadProcessMemory on this process
//! faults the pages in kernel mode; a read fault maps a private zeroed page,
//! so the worker's later writes take none.

use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};

const CHUNK: usize = crate::CHUNK;
/// Carved bytes before the helper starts.
const START: usize = 256 << 20;
/// Least and most region kept faulted in above the top.
const LEAD_MIN: usize = 16 << 20;
const LEAD_MAX: usize = 256 << 20;

/// The region's first carve, or 0 before it.
static FIRST: AtomicUsize = AtomicUsize::new(0);
static STARTED: AtomicBool = AtomicBool::new(false);
/// Set by [`disable`]: no helper starts.
static DISABLED: AtomicBool = AtomicBool::new(false);
static TOP: AtomicPtr<AtomicUsize> = AtomicPtr::new(std::ptr::null_mut());
static END: AtomicPtr<AtomicUsize> = AtomicPtr::new(std::ptr::null_mut());
/// Bumped by carves while the helper sleeps on it.
static WAKE: AtomicU32 = AtomicU32::new(0);
static SLEEPING: AtomicBool = AtomicBool::new(false);
/// Bytes the helper faulted in, for `--stats`.
pub static FAULTED: AtomicUsize = AtomicUsize::new(0);

/// Commit `size` bytes at `base`, a chunk the bump allocator just claimed
/// from its region `top..end`: within its one reservation, or as a separate
/// reservation of its own when `separate`. Only chunks of the one
/// reservation are faulted in ahead; the helper commits within it as well.
pub fn commit(
    base: usize,
    size: usize,
    separate: bool,
    top: &'static AtomicUsize,
    end: &'static AtomicUsize,
) -> *mut std::ffi::c_void {
    use windows_sys::Win32::System::Memory::{MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};
    let flags = MEM_COMMIT | if separate { MEM_RESERVE } else { 0 };
    // SAFETY: commits part of the caller's own claimed range.
    let address = unsafe { VirtualAlloc(base as *const _, size, flags, PAGE_READWRITE) };
    if !address.is_null() && !separate {
        claimed(base, top, end);
    }
    address
}

/// Start no helper from now on (one already running carries on).
pub fn disable() {
    DISABLED.store(true, Ordering::Relaxed);
}

#[inline]
fn claimed(base: usize, top: &'static AtomicUsize, end: &'static AtomicUsize) {
    if STARTED.load(Ordering::Relaxed) {
        // Pairs with the helper's fence: the carve that moved the top
        // precedes this, so either the helper sees the new top or this sees
        // it asleep. It sleeps without a timeout.
        std::sync::atomic::fence(Ordering::SeqCst);
        if SLEEPING.load(Ordering::Relaxed) {
            wake();
        }
        return;
    }
    let first = match FIRST.compare_exchange(0, base, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(_) => base,
        Err(first) => first,
    };
    if top.load(Ordering::Relaxed).saturating_sub(first) >= START {
        start(top, end);
    }
}

#[cold]
fn wake() {
    WAKE.fetch_add(1, Ordering::Release);
    // SAFETY: WAKE is a static the helper waits on.
    unsafe { windows_sys::Win32::System::Threading::WakeByAddressSingle((&raw const WAKE).cast()) };
}

#[cold]
fn start(top: &'static AtomicUsize, end: &'static AtomicUsize) {
    if STARTED.swap(true, Ordering::AcqRel) || DISABLED.load(Ordering::Relaxed) || bald_env::prefault_disabled() {
        return;
    }
    TOP.store(std::ptr::from_ref(top).cast_mut(), Ordering::Release);
    END.store(std::ptr::from_ref(end).cast_mut(), Ordering::Release);
    use windows_sys::Win32::System::Threading::{CreateThread, SetThreadPriority, THREAD_PRIORITY_BELOW_NORMAL};
    // CreateThread rather than std: this runs inside the global allocator,
    // and std's spawn allocates.
    // SAFETY: helper takes no argument and runs for the process's lifetime.
    let thread =
        unsafe { CreateThread(std::ptr::null(), 64 << 10, Some(helper), std::ptr::null(), 0, std::ptr::null_mut()) };
    if !thread.is_null() {
        // Below normal: the critical path's workers come first when both are ready.
        // SAFETY: a thread handle this function owns.
        unsafe {
            SetThreadPriority(thread, THREAD_PRIORITY_BELOW_NORMAL);
            windows_sys::Win32::Foundation::CloseHandle(thread);
        }
    }
}

unsafe extern "system" fn helper(_: *mut std::ffi::c_void) -> u32 {
    use windows_sys::Win32::System::Diagnostics::Debug::ReadProcessMemory;
    use windows_sys::Win32::System::Memory::{MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};
    use windows_sys::Win32::System::Threading::{GetCurrentProcess, INFINITE, WaitOnAddress};
    // SAFETY: start stored both before spawning this thread.
    let (top, end) = unsafe { (&*TOP.load(Ordering::Acquire), &*END.load(Ordering::Acquire)) };
    // SAFETY: a fresh private scratch buffer, outside the global allocator.
    let scratch = unsafe { VirtualAlloc(std::ptr::null(), CHUNK, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE) };
    if scratch.is_null() {
        return 0;
    }
    let first = FIRST.load(Ordering::Relaxed);
    let mut done = first;
    loop {
        let current = top.load(Ordering::Relaxed);
        // Fallen behind: chunks below the top are already the workers'.
        // Chunks are CHUNK steps from the region's start, which Windows
        // aligns only to 64 KiB.
        done = done.max(first + (current - first).next_multiple_of(CHUNK));
        let lead = ((current - first) / 2).clamp(LEAD_MIN, LEAD_MAX);
        if done < current + lead && done + CHUNK <= end.load(Ordering::Relaxed) {
            let mut read = 0;
            // SAFETY: commits part of the allocator's own reservation (as its
            // carve will) and copies it out; nothing is written to it.
            unsafe {
                if VirtualAlloc(done as *const _, CHUNK, MEM_COMMIT, PAGE_READWRITE).is_null() {
                    return 0;
                }
                ReadProcessMemory(GetCurrentProcess(), done as *const _, scratch, CHUNK, &mut read);
            }
            FAULTED.fetch_add(CHUNK, Ordering::Relaxed);
            done += CHUNK;
            continue;
        }
        let seen = WAKE.load(Ordering::Acquire);
        SLEEPING.store(true, Ordering::Relaxed);
        // Recheck after announcing (see `claimed`): a carve between the check
        // and the wait would otherwise go unseen, and an idle helper, as in a
        // host process between links, waits without waking.
        std::sync::atomic::fence(Ordering::SeqCst);
        if top.load(Ordering::Relaxed) == current {
            // SAFETY: waits on a static for a change from `seen`.
            unsafe { WaitOnAddress((&raw const WAKE).cast(), (&raw const seen).cast(), 4, INFINITE) };
        }
        SLEEPING.store(false, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RESERVE, MEMORY_BASIC_INFORMATION, PAGE_READWRITE, VirtualAlloc, VirtualQuery,
    };

    static TOP: AtomicUsize = AtomicUsize::new(0);
    static END: AtomicUsize = AtomicUsize::new(0);

    fn committed(address: usize) -> bool {
        let mut info: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
        // SAFETY: queries this process's own address space into a local record.
        unsafe { VirtualQuery(address as *const _, &mut info, std::mem::size_of_val(&info)) };
        info.State == MEM_COMMIT
    }

    #[test]
    fn helper_faults_chunks_in_above_the_top_once_a_region_is_large() {
        const SIZE: usize = 1 << 30;
        // SAFETY: a reservation for this test alone, never released.
        let reservation = unsafe { VirtualAlloc(std::ptr::null(), SIZE, MEM_RESERVE, PAGE_READWRITE) } as usize;
        assert_ne!(reservation, 0);
        // A region that does not start on a CHUNK boundary, as the allocator's
        // need not: the helper's chunks must still be the allocator's.
        let base = reservation + if reservation.is_multiple_of(super::CHUNK) { 64 << 10 } else { 0 };
        END.store(reservation + SIZE, Ordering::Relaxed);
        // A small region's carves start nothing.
        TOP.store(base + super::CHUNK, Ordering::Relaxed);
        assert!(!super::commit(base, super::CHUNK, false, &TOP, &END).is_null());
        assert!(!super::STARTED.load(Ordering::Relaxed));
        // Past START, the helper commits and faults the chunks above the top.
        let top = base + super::START;
        TOP.store(top, Ordering::Relaxed);
        assert!(!super::commit(top - super::CHUNK, super::CHUNK, false, &TOP, &END).is_null());
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while super::FAULTED.load(Ordering::Relaxed) < super::LEAD_MIN && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        assert!(super::FAULTED.load(Ordering::Relaxed) >= super::LEAD_MIN);
        assert!(committed(top) && committed(top + super::LEAD_MIN - 1));
        // Never the region below the top, which the carves own.
        assert!(!committed(base + 2 * super::CHUNK));
    }
}
