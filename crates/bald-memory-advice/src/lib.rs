//! Bound optional huge-page advice to free high-order memory and headroom.

#[cfg(target_os = "linux")]
mod available;
pub mod pages;
#[cfg(target_os = "linux")]
pub mod pressure;
pub mod process_heap;
#[cfg(unix)]
pub mod reservation;
use std::sync::atomic::{AtomicUsize, Ordering};

static HEAP: AtomicUsize = AtomicUsize::new(usize::MAX);
static ARENA: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Large one-off heap buffers: bounded by all observed free huge memory.
static LARGE: AtomicUsize = AtomicUsize::new(usize::MAX);
static SMALL_METADATA_BUDGET: AtomicUsize = AtomicUsize::new(0);
#[cfg(any(unix, test))]
const HUGE: usize = 2 << 20;

/// Set by [`keep_thp_off`].
static THP_OFF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The process entry turned transparent huge pages off for the link
/// (`PR_SET_THP_DISABLE`): advice below is skipped, and an inherited flag
/// is kept. [`metadata_pages`] lifts it while the link builds its symbol
/// metadata. `output_folios_if` can also lift it during ELF output.
pub fn keep_thp_off() {
    THP_OFF.store(true, Ordering::Relaxed);
}

/// While an ELF link reads and resolves its inputs (from the end of startup
/// to the end of symbol resolution), the allocator's own huge-page advice
/// takes effect: `on` lifts the `PR_SET_THP_DISABLE` of [`keep_thp_off`],
/// and `!on` sets it again. Bald's advice below stays off.
///
/// Those phases fill dense metadata, often on a few threads, and a 2 MiB
/// fault saves 511 faults there. Startup, layout and write lost to them
/// on the Ryzen (see also the ext4 exception in `output_folios_if`):
/// one thread zeroes 2 MiB at once, cache-cold, while others wait, and
/// partly freed huge pages split. On the Ryzen 7950X3D (2026-12-17,
/// against huge pages off throughout): custom-sections (thousands of
/// sections) 1.13x, bevy-dylib and the archive rows 1.01-1.02x, every
/// other scorecard row and the 21 README links level or faster. Huge pages
/// throughout made w10-rust-dbg 27% slower; from startup to the end of
/// layout, 3% slower.
pub fn metadata_pages(on: bool) {
    #[cfg(target_os = "linux")]
    if THP_OFF.load(Ordering::Relaxed) {
        let _ = nix::sys::prctl::set_thp_disable(!on);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = on;
}

/// Lift the process-wide restriction while an ELF link maps and writes an
/// output that can use large folios. The flag also blocks huge-page advice
/// on shared files. Bald's own heap advice stays off, as in [`metadata_pages`].
///
/// Check the filesystem only for a link with this policy. Restore the flag
/// on return (including errors) only if this guard actually lifted it.
#[cfg(target_os = "linux")]
#[must_use = "keep the guard until the parallel writers have finished"]
pub fn output_folios_if(eligible: impl FnOnce() -> bool) -> impl Drop {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            if self.0 {
                let _ = nix::sys::prctl::set_thp_disable(true);
            }
        }
    }
    Restore(
        THP_OFF.load(Ordering::Relaxed)
            && eligible()
            && thp_disable_mode() == 1
            && nix::sys::prctl::set_thp_disable(false).is_ok(),
    )
}

/// A Wasm or PE link takes transparent huge pages throughout, Bald's advice
/// included: undo [`keep_thp_off`] before the link advises its heap. Mach-O
/// links keep them off: small ones (most Apple-target links) were 5-20%
/// faster without them, and no phase window or input size kept that while
/// recovering the 5-10% they saved larger real links (2026-12-18).
///
/// A PE link lifts them on its pool: lifted before the workers start, tiny
/// DLLs took 5-7% longer. Against huge pages off on the Ryzen 7950X3D
/// (2026-12-18): MinGW ripgrep 0.72x the time, MSVC-target SQLite 0.82x and
/// zstd 0.85x, synthetic 500-, 2000- and 8000-object DLLs 0.97x, 0.90x and
/// 0.90x.
///
/// Wasm links fill Bald's bump heap from start to finish, and every phase
/// faulted 4 KiB pages without the advice. Against huge pages off
/// throughout, on the Ryzen 7950X3D (2026-12-18): large-code cases
/// 1.26-1.54x, ripgrep 1.11-1.25x, the scaled core cases up to 1.49x, tiny
/// links level. Lifting them only up to the end of input loading,
/// resolution or layout kept 5-50% of those losses.
pub fn allow_thp_for_link() {
    #[cfg(target_os = "linux")]
    if THP_OFF.swap(false, Ordering::Relaxed) {
        let _ = nix::sys::prctl::set_thp_disable(false);
    }
}

/// Undo a `PR_SET_THP_DISABLE` inherited from a parent process: the flag
/// survives fork and exec and silently turns off transparent huge pages,
/// and with them every huge-page decision below. Mold clears it too.
/// Nothing to undo after [`keep_thp_off`].
pub fn clear_inherited_thp_disable() {
    #[cfg(target_os = "linux")]
    if !THP_OFF.load(Ordering::Relaxed) && thp_disable_mode() == 1 {
        let _ = nix::sys::prctl::set_thp_disable(false);
    }
}

// Only 1 means fully disabled. The boolean getter in nix also treats
// PR_THP_DISABLE_EXCEPT_ADVISED (mode 3) as disabled.
#[cfg(target_os = "linux")]
fn thp_disable_mode() -> libc::c_int {
    // SAFETY: this prctl query takes no pointers.
    unsafe { libc::prctl(libc::PR_GET_THP_DISABLE, 0, 0, 0, 0) }
}

/// Configure before link workers start. Large links reserve a third of the
/// observed high-order free memory for arenas and a sixth for the global
/// allocator. This is a conservative snapshot, not a promise that other
/// processes cannot consume it.
pub fn configure(input_bytes: u64) {
    #[cfg(not(target_os = "linux"))]
    let _ = input_bytes;
    #[cfg(target_os = "linux")]
    SMALL_METADATA_BUDGET.store(0, Ordering::Relaxed);
    // With transparent huge pages off every grant below is moot (`advise`
    // returns at once): skip pricing them, and the pressure watch's rereads
    // of /proc/buddyinfo on allocating threads during the link.
    #[cfg(target_os = "linux")]
    if THP_OFF.load(Ordering::Relaxed) {
        return;
    }
    #[cfg(target_os = "linux")]
    if let Ok(buddy) = std::fs::read_to_string("/proc/buddyinfo") {
        // The allocator's huge-page alignment policy is 2 MiB on this route.
        let page = pages::page_size();
        if page > 0 {
            let bytes = free_huge_bytes(&buddy, page);
            // This snapshot goes stale as the link runs.
            pressure::watch(bytes);
            // Large debug links can require roughly half their input size in
            // anonymous metadata. Leave the ordinary policy alone when that
            // working set fits in a quarter of high-order memory. Beyond that,
            // the output's page cache splits the remaining free blocks first,
            // and advised faults turn into synchronous compaction and direct
            // reclaim. Cap advice at half of free huge memory (three quarters
            // stalled arm64 Chrome debug). When even all of it would not cover
            // the working set, give advice up: compaction stalls cost more
            // than the huge pages save.
            if input_bytes / 2 <= bytes as u64 / 4 {
                return;
            }
            let total = if (bytes as u64) < input_bytes / 2 {
                // A small metadata working set can use bounded advice even
                // when clean file cache fragments the free huge-page pool.
                // Keep the giant-link fallback unless that estimate fits in
                // one sixteenth of available memory, cgroup limits included.
                // Even then, keep the half-of-free-huge cap every other
                // fragmented link uses: advice past it compacts on fault, and
                // with no 2 MiB block free even sub-GiB grants cost 5-9%.
                let budget = available::memory().map_or(0, |available| small_link_budget(input_bytes, available));
                let budget = budget.min(bytes / 2);
                if page == 4096 {
                    SMALL_METADATA_BUDGET.store(budget, Ordering::Relaxed);
                }
                budget
            } else {
                bytes / 2
            };
            // Large buffers outside the magazine take huge pages from free
            // blocks but not past them: on fragmented memory, unbounded
            // advice made their faults compact synchronously, while a share
            // of half of free huge memory left too many of them on small pages.
            LARGE.store(bytes / HUGE * HUGE, Ordering::Relaxed);
            HEAP.store(total / 3 / HUGE * HUGE, Ordering::Relaxed);
            ARENA.store(total * 2 / 3 / HUGE * HUGE, Ordering::Relaxed);
        }
    }
}

/// Narrow pools linking a substantial input use their first arena blocks,
/// unlike tiny commands for which partial huge pages waste zeroing work.
/// Keep the same total advice cap; merely make earlier blocks eligible.
fn early_arena_huge_pages(workers: usize) -> bool {
    (1..=4).contains(&workers) && SMALL_METADATA_BUDGET.load(Ordering::Relaxed) != 0
}

/// Small commands in wider pools avoid faulting partially used huge pages.
/// A bounded substantial input in a narrow pool uses those early blocks.
pub fn arena_huge_min(workers: Option<usize>) -> usize {
    if workers.is_some_and(|workers| workers >= 4 && !early_arena_huge_pages(workers)) { 16 << 20 } else { 2 << 20 }
}

/// Whether buffers filled as soon as they are allocated take huge pages.
/// A huge-page fault zeroes 2 MiB on one worker; a wide pool spreads small
/// faults over more cores instead. Linking CMake's debug build for s390x,
/// whose 1.3 GB of objects are transcoded into such buffers, took 9% less
/// time with them at 8 workers and 3-6% more at 16-24 (2026-12-11, i9).
pub fn filled_huge_pages(workers: Option<usize>) -> bool {
    workers.is_none_or(|workers| workers <= 8)
}

#[cfg(any(target_os = "linux", test))]
fn small_link_budget(input: u64, available: u64) -> usize {
    let metadata = input / 2;
    if metadata == 0 || metadata > available / 16 {
        return 0;
    }
    usize::try_from(metadata).unwrap_or(0) / HUGE * HUGE
}

#[cfg(any(target_os = "linux", test))]
fn free_huge_bytes(buddy: &str, page: usize) -> usize {
    let mut total = 0usize;
    for line in buddy.lines() {
        let mut fields = line.split_whitespace();
        if fields.next() != Some("Node") {
            continue;
        }
        let _node = fields.next();
        if fields.next() != Some("zone") || fields.next() != Some("Normal") {
            continue;
        }
        for (order, count) in fields.enumerate() {
            let Some(block) = page.checked_shl(order as u32) else {
                continue;
            };
            if block >= HUGE
                && let Ok(count) = count.parse::<usize>()
            {
                total = total.saturating_add(block.saturating_mul(count));
            }
        }
    }
    total
}

#[cfg(any(target_os = "linux", test))]
fn claim(budget: &AtomicUsize, bytes: usize) -> usize {
    let mut left = budget.load(Ordering::Relaxed);
    loop {
        if left == usize::MAX {
            return bytes;
        }
        let grant = bytes.min(left) / HUGE * HUGE;
        match budget.compare_exchange_weak(left, left - grant, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return grant,
            Err(actual) => left = actual,
        }
    }
}

/// # Safety
/// The range must be a retained page-aligned anonymous mapping.
pub unsafe fn heap(address: *mut libc::c_void, bytes: usize) {
    unsafe {
        advise(address, bytes, &HEAP);
    }
}

/// # Safety
/// The range must consist of whole pages inside a live heap allocation or a
/// retained private anonymous mapping.
pub unsafe fn large_heap(address: *mut libc::c_void, bytes: usize) {
    #[cfg(target_os = "linux")]
    pressure::poll();
    unsafe {
        advise(address, bytes, &LARGE);
    }
}

/// `large_heap` for the whole `granule`-aligned pages inside an allocation,
/// leaving the partial pages at either end, which may hold a neighbour's
/// bytes, as they are. `granule` must be a power of two no smaller than the
/// system page.
///
/// # Safety
/// `address..address + bytes` must be a live heap allocation or lie inside a
/// retained private anonymous mapping.
pub unsafe fn large_heap_within(address: *mut u8, bytes: usize, granule: usize) {
    debug_assert!(granule.is_power_of_two());
    let address = address as usize;
    let (Some(start), Some(end)) = (address.checked_next_multiple_of(granule), address.checked_add(bytes)) else {
        return;
    };
    let end = end & !(granule - 1);
    if end > start {
        // Bounded by free huge memory: with free memory fragmented,
        // unbudgeted advice turned these faults into synchronous compaction.
        // SAFETY: only whole pages inside the caller's allocation are
        // advised; advice never discards or writes data.
        unsafe {
            large_heap(start as *mut libc::c_void, end - start);
        }
    }
}

/// Link arenas stay on small pages on x86-64. Their per-worker blocks are
/// partly used and each huge-page fault zeroes 2 MiB synchronously; with
/// no arena advice (heap and large-buffer advice unchanged), on a 16-core
/// Zen 4 host with free huge memory, Zed's debug link took 29 ms less (-3.2%),
/// Bevy's dylib 13 ms, Chrome debug 85 ms, Clang debug 143 ms (-6.4%), and
/// no scorecard workload got slower.
const ARENA_HUGE_PAGES: bool = !cfg!(target_arch = "x86_64");

/// # Safety
/// The range must be a retained page-aligned anonymous mapping.
pub unsafe fn arena(address: *mut libc::c_void, bytes: usize) {
    if !ARENA_HUGE_PAGES {
        return;
    }
    #[cfg(target_os = "linux")]
    pressure::poll();
    unsafe {
        advise(address, bytes, &ARENA);
    }
}

/// Grant no more huge-page advice from any budget.
#[cfg(target_os = "linux")]
fn withdraw_budgets() {
    for budget in [&HEAP, &ARENA, &LARGE] {
        budget.store(0, Ordering::Relaxed);
    }
}

#[cfg(all(test, target_os = "linux"))]
fn granted_after_withdrawal() -> usize {
    claim(&HEAP, HUGE) + claim(&ARENA, HUGE) + claim(&LARGE, HUGE)
}

unsafe fn advise(address: *mut libc::c_void, bytes: usize, budget: &AtomicUsize) {
    #[cfg(target_os = "linux")]
    {
        // Each call takes the mmap lock for writing; with THP off it changes nothing.
        if THP_OFF.load(Ordering::Relaxed) {
            return;
        }
        let granted = claim(budget, bytes);
        if granted > 0 {
            unsafe {
                libc::madvise(address, granted, libc::MADV_HUGEPAGE);
            }
        }
        if granted < bytes {
            // Advice changes page policy only; it never discards live bytes.
            unsafe {
                libc::madvise(address.cast::<u8>().add(granted).cast(), bytes - granted, libc::MADV_NOHUGEPAGE);
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (address, bytes, budget);
}

/// Whether the ARM seed policy's 2-MiB huge-page geometry applies.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[cold]
#[inline(never)]
pub fn arm_seed_page_size_supported() -> bool {
    pages::page_size() == 4096
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn inherited_thp_disable_is_cleared() {
        use nix::sys::prctl::set_thp_disable;
        set_thp_disable(true).unwrap();
        assert_eq!(thp_disable_mode(), 1);
        clear_inherited_thp_disable();
        assert_eq!(thp_disable_mode(), 0);

        // Newer kernels also support disabling THP except on advised regions.
        const EXCEPT_ADVISED: libc::c_ulong = 1 << 1;
        // SAFETY: this prctl sets a process policy with scalar arguments.
        if unsafe { libc::prctl(libc::PR_SET_THP_DISABLE, 1, EXCEPT_ADVISED, 0, 0) } == 0 {
            clear_inherited_thp_disable();
            let mode = thp_disable_mode();
            set_thp_disable(false).unwrap();
            assert_eq!(mode, 3);
        }
    }
    #[test]
    fn counts_only_free_normal_blocks_large_enough_for_huge_pages() {
        let data = "Node 0, zone Normal 1 2 3 4 5 6 7 8 9 10 11\nNode 0, zone DMA32 0 0 0 0 0 0 0 0 0 99 99";
        assert_eq!(free_huge_bytes(data, 4096), (10 + 22) * HUGE);
    }
    #[test]
    fn budget_is_shared_and_never_overdrawn() {
        let budget = AtomicUsize::new(5 * HUGE);
        assert_eq!(claim(&budget, 3 * HUGE), 3 * HUGE);
        assert_eq!(claim(&budget, 4 * HUGE), 2 * HUGE);
        assert_eq!(claim(&budget, HUGE), 0);
    }

    #[test]
    fn small_link_allowance_is_bounded_and_keeps_pressure_cases_disabled() {
        assert_eq!(small_link_budget(1 << 30, 8 << 30), 512 << 20);
        assert_eq!(small_link_budget((1 << 30) + 2, 8 << 30), 0);
        assert_eq!(small_link_budget(10 << 20, 80 << 20), 4 << 20);
        assert_eq!(small_link_budget(1 << 30, 0), 0);
        assert_eq!(small_link_budget(0, u64::MAX), 0);
        assert_eq!(small_link_budget(u64::MAX, u64::MAX), 0);
    }

    #[test]
    fn early_arena_advice_needs_a_bounded_allowance_and_narrow_pool() {
        assert_eq!(arena_huge_min(None), 2 << 20);
        SMALL_METADATA_BUDGET.store(HUGE, Ordering::Relaxed);
        for workers in 1..=4 {
            assert!(early_arena_huge_pages(workers));
        }
        for workers in [0, 5, 8, 16, 64] {
            assert!(!early_arena_huge_pages(workers));
        }
        assert_eq!(arena_huge_min(Some(4)), 2 << 20);
        assert_eq!(arena_huge_min(Some(5)), 16 << 20);
        SMALL_METADATA_BUDGET.store(0, Ordering::Relaxed);
        assert!(!early_arena_huge_pages(4));
        assert_eq!(arena_huge_min(Some(3)), 2 << 20);
        assert_eq!(arena_huge_min(Some(4)), 16 << 20);
    }
}
