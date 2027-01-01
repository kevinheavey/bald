//! Bound optional huge-page advice to free high-order memory and headroom.

pub mod huge;
#[cfg(target_os = "linux")]
pub mod limit;
pub mod pages;
#[cfg(target_os = "linux")]
pub mod pressure;
pub mod process_heap;
#[cfg(unix)]
pub mod reservation;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};

static HEAP: AtomicUsize = AtomicUsize::new(usize::MAX);
static ARENA: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Large one-off heap buffers: bounded by all observed free huge memory.
static LARGE: AtomicUsize = AtomicUsize::new(usize::MAX);
static SMALL_METADATA_BUDGET: AtomicUsize = AtomicUsize::new(0);
const HUGE: usize = 2 << 20;

/// Set by [`keep_thp_off`].
static THP_OFF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The inputs' bytes from which an ELF link on x86-64 fills huge pages: smaller
/// metadata sets waste partly used ones (w6-nogc: 6% slower at 4 threads).
pub const LARGE_METADATA_INPUTS: u64 = 256 << 20;

// A small or unpriced link lets the allocator use huge pages until resolution.
// A large link can also advise the heap and arenas through layout, unless
// the kernel is short of free huge pages. The allocator's own advice on its
// initial arena predates the link and is outside all three budgets.
const ALLOCATOR_ONLY: u8 = 0;
const ADVISED: u8 = 1;
#[cfg(target_os = "linux")]
const SCARCE: u8 = 2;
static METADATA: AtomicU8 = AtomicU8::new(ALLOCATOR_ONLY);

fn metadata_advice() -> bool {
    METADATA.load(Ordering::Relaxed) == ADVISED
}

#[cfg(target_os = "linux")]
fn large_metadata_policy(free: usize) -> u8 {
    if free < 8 * HUGE { SCARCE } else { ADVISED }
}

/// The process entry turned transparent huge pages off for the link
/// (`PR_SET_THP_DISABLE`): advice below is skipped, and an inherited flag
/// is kept. [`metadata_pages`] lifts it while the link builds its symbol
/// metadata. `output_folios_if` can also lift it during ELF output.
pub fn keep_thp_off() {
    THP_OFF.store(true, Ordering::Relaxed);
}

/// Turn transparent huge pages off for this process and keep them so, as
/// [`keep_thp_off`]: for an entry point that owns its process.
#[cfg(target_os = "linux")]
pub fn turn_thp_off() {
    let _ = nix::sys::prctl::set_thp_disable(true);
    keep_thp_off();
}

/// Pass `true` while ELF reads and resolves inputs to let the allocator
/// use huge pages for dense metadata, subject to the free pages observed
/// by [`configure`]. Only a large link with enough free also advises its
/// heap and arenas.
/// Pass `false` to restore the restriction from [`keep_thp_off`].
/// See `clanker-docs/performance-notes.md` for the policy measurements.
pub fn metadata_pages(on: bool) {
    #[cfg(target_os = "linux")]
    if THP_OFF.load(Ordering::Relaxed) {
        if on && METADATA.load(Ordering::Relaxed) != SCARCE {
            let _ = nix::sys::prctl::set_thp_disable(false);
            // Pressure can revoke the allowance while we lift the flag.
            if METADATA.load(Ordering::Relaxed) != SCARCE {
                return;
            }
        }
        if !on {
            // A later withdrawal must leave output_folios_if alone.
            METADATA.store(ALLOCATOR_ONLY, Ordering::Relaxed);
        }
        let _ = nix::sys::prctl::set_thp_disable(true);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = on;
}

/// A large ELF link with enough free blocks advises the heap and arenas
/// through layout. Cap the advice at three quarters of the free blocks
/// unless the estimated metadata fits in a quarter of them.
#[cfg(target_os = "linux")]
fn advise_metadata(input_bytes: u64) {
    if let Ok(buddy) = std::fs::read_to_string("/proc/buddyinfo") {
        let bytes = bald_available_memory::free_block_bytes(&buddy, pages::page_size(), HUGE);
        let policy = large_metadata_policy(bytes);
        if policy == ADVISED && !fits_free_huge_pages(input_bytes, bytes) {
            set_budgets(bytes / 4, bytes / 2);
        }
        // A worker can withdraw the allowance as soon as the watch starts.
        METADATA.store(policy, Ordering::Relaxed);
        if policy == ADVISED {
            pressure::watch(bytes);
        }
    }
}

/// Whether a link's anonymous metadata, roughly half its input size, fits in
/// a quarter of the free huge pages.
#[cfg(any(target_os = "linux", test))]
fn fits_free_huge_pages(input_bytes: u64, free: usize) -> bool {
    input_bytes / 2 <= free as u64 / 4
}

/// Whether advice would change nothing in this process.
#[cfg(target_os = "linux")]
fn advice_is_moot() -> bool {
    THP_OFF.load(Ordering::Relaxed) && !metadata_advice()
}

/// Symbols are resolved: end the window of [`metadata_pages`], unless
/// [`configure`] keeps it open until layout is done.
pub fn metadata_resolved() {
    if !metadata_advice() {
        metadata_pages(false);
    }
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

/// Nothing to lift here.
#[cfg(not(target_os = "linux"))]
#[must_use = "keep the guard until the parallel writers have finished"]
pub fn output_folios_if(_eligible: impl FnOnce() -> bool) -> impl Drop {
    struct Nothing;
    impl Drop for Nothing {
        fn drop(&mut self) {}
    }
    Nothing
}

/// Allow transparent huge pages and heap advice throughout Wasm and PE
/// links. PE calls this on its worker pool to avoid slowing tiny DLLs.
/// Mach-O calls it for all but small links, which are faster without.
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

/// Bound the advice for large buffers to `large` bytes, and that for the
/// allocator and the arenas together to `metadata`.
#[cfg(target_os = "linux")]
fn set_budgets(large: usize, metadata: usize) {
    LARGE.store(large / HUGE * HUGE, Ordering::Relaxed);
    HEAP.store(metadata / 3 / HUGE * HUGE, Ordering::Relaxed);
    ARENA.store(metadata * 2 / 3 / HUGE * HUGE, Ordering::Relaxed);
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
    // With transparent huge pages off, only a large ELF link's advice counts.
    // For the others every grant below is moot (`advise`
    // returns at once): skip pricing them, and the pressure watch's rereads
    // of /proc/buddyinfo on allocating threads during the link.
    #[cfg(target_os = "linux")]
    if THP_OFF.load(Ordering::Relaxed) {
        if input_bytes >= LARGE_METADATA_INPUTS {
            advise_metadata(input_bytes);
        }
        return;
    }
    #[cfg(target_os = "linux")]
    if let Ok(buddy) = std::fs::read_to_string("/proc/buddyinfo") {
        // The allocator's huge-page alignment policy is 2 MiB on this route.
        let page = pages::page_size();
        if page > 0 {
            let bytes = bald_available_memory::free_block_bytes(&buddy, page, HUGE);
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
            if fits_free_huge_pages(input_bytes, bytes) {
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
                let budget =
                    bald_available_memory::memory().map_or(0, |available| small_link_budget(input_bytes, available));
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
            set_budgets(bytes, total);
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
/// A bounded substantial input in a narrow pool uses those early blocks, as
/// does a large ELF link in any pool.
pub fn arena_huge_min(workers: Option<usize>) -> usize {
    if metadata_advice() {
        return HUGE;
    }
    if workers.is_some_and(|workers| workers >= 4 && !early_arena_huge_pages(workers)) { 16 << 20 } else { HUGE }
}

/// Use huge pages for immediately filled buffers in narrow pools.
/// Wider pools spread the cost of zeroing 4 KiB pages across more cores.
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
    // SAFETY: the caller retains these pages for the duration of the advice.
    unsafe { huge::Pages::from_raw(address, bytes) }.advise(&HEAP);
}

/// # Safety
/// The range must consist of whole pages inside a live heap allocation or a
/// retained private anonymous mapping.
pub unsafe fn large_heap(address: *mut libc::c_void, bytes: usize) {
    #[cfg(target_os = "linux")]
    pressure::poll();
    // SAFETY: the caller retains these pages for the duration of the advice.
    unsafe { huge::Pages::from_raw(address, bytes) }.advise(&LARGE);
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

/// Partly used worker arenas on x86-64 waste work zeroing 2 MiB per fault. A
/// large ELF link fills them: Chrome's workers read 20 MiB of objects each.
fn arena_huge_pages() -> bool {
    !cfg!(target_arch = "x86_64") || metadata_advice()
}

/// # Safety
/// The range must be a retained page-aligned anonymous mapping.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub unsafe fn arena(address: *mut libc::c_void, bytes: usize) {
    // SAFETY: the caller retains this arena throughout the advice.
    unsafe { huge::Pages::from_raw(address, bytes) }.advise_arena();
}

#[cfg(target_os = "linux")]
fn withdraw_metadata(policy: &AtomicU8) -> bool {
    policy.compare_exchange(ADVISED, SCARCE, Ordering::Relaxed, Ordering::Relaxed).is_ok()
}

/// Grant no more huge-page advice from any budget.
#[cfg(target_os = "linux")]
fn withdraw_budgets() {
    // Faults in already advised memory can still compact synchronously.
    // Close only a large ELF link's window. Other formats and explicit
    // allocator settings never entered this state.
    if withdraw_metadata(&METADATA) {
        let _ = nix::sys::prctl::set_thp_disable(true);
    }
    for budget in [&HEAP, &ARENA, &LARGE] {
        budget.store(0, Ordering::Relaxed);
    }
}

#[cfg(all(test, target_os = "linux"))]
fn granted_after_withdrawal() -> usize {
    claim(&HEAP, HUGE) + claim(&ARENA, HUGE) + claim(&LARGE, HUGE)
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
    #[cfg(target_os = "linux")]
    #[test]
    fn scarcity_also_blocks_the_allocators_own_advice() {
        assert_eq!(large_metadata_policy(0), SCARCE);
        assert_eq!(large_metadata_policy(8 * HUGE - 1), SCARCE);
        let policy = AtomicU8::new(large_metadata_policy(8 * HUGE));
        assert!(withdraw_metadata(&policy));
        assert_eq!(policy.load(Ordering::Relaxed), SCARCE);
        assert!(!withdraw_metadata(&policy));
        assert!(!withdraw_metadata(&AtomicU8::new(ALLOCATOR_ONLY)));
    }

    #[test]
    fn metadata_advice_leaves_most_free_huge_pages_alone() {
        assert!(fits_free_huge_pages(1 << 30, 2 << 30));
        assert!(!fits_free_huge_pages((1 << 30) + 2, 2 << 30));
        assert!(!fits_free_huge_pages(256 << 20, 0));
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
