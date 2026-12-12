//! Dropping a link's read-only input pages once nothing reads them again.
#[cfg(target_os = "linux")]
use bald_memory_advice::pages::input_discard_chunks;
#[cfg(target_os = "linux")]
use memmap2::Mmap;
#[cfg(target_os = "linux")]
use std::sync::atomic::Ordering;

/// `mappings` as page-discard ranges and their total bytes, or no ranges
/// when they are too small for parallel discard to beat ordinary teardown.
#[cfg(target_os = "linux")]
pub fn chunks(mappings: &[&Mmap]) -> (Vec<(usize, usize)>, usize) {
    // Below this scale, extra madvise calls and worker startup can cost more than the ordinary teardown they replace.
    let mapped_bytes = mappings.iter().fold(0usize, |n, map| n.saturating_add(map.len()));
    if mapped_bytes < 256 << 20 {
        return (Vec::new(), mapped_bytes);
    }
    // A file's partial last page belongs to its mapping too. Combine adjacent owned mappings before advising them, so the kernel can
    // batch page-table teardown and TLB invalidation across input files.
    // Thousands of separate calls slowed compact-host no-fork exits.
    // SAFETY: sysconf reads a scalar process property without pointers.
    let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).unwrap_or(0);
    let ranges = mappings.iter().map(|map| (map.as_ptr() as usize, map.len())).collect();
    let chunks = input_discard_chunks(ranges, page);
    (chunks, mapped_bytes)
}

/// Discard `chunks`, `mapped_bytes` in all, on up to `requested_workers`
/// workers: `pool`'s when the link retained one, else scoped threads.
#[cfg(target_os = "linux")]
pub fn discard(
    par: &bald_par::Par,
    chunks: &[(usize, usize)],
    mapped_bytes: usize,
    requested_workers: usize,
    pool: Option<&rayon::ThreadPool>,
) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let limit = if mapped_bytes < 2 << 30 { 4 } else { 16 };
    let workers = requested_workers.clamp(1, limit).min(chunks.len());
    let discard = || loop {
        let index = next.fetch_add(1, Ordering::Relaxed);
        let Some(&(address, len)) = chunks.get(index) else {
            break;
        };
        // SAFETY: disjoint page-aligned ranges of retained read-only
        // mappings; advice preserves virtual mappings and file bytes.
        unsafe {
            libc::madvise(address as *mut _, len, libc::MADV_DONTNEED);
        }
    };
    if let Some(pool) = pool {
        use rayon::prelude::*;
        let workers = requested_workers.clamp(1, 32).min(pool.current_num_threads()).min(chunks.len());
        par.install_in(pool, |par| par.into_iter(0..workers).for_each(|_| discard()));
    } else {
        bald_execution::threads::scope(|scope| {
            for _ in 1..workers {
                scope.spawn(discard);
            }
            discard();
        });
    }
}
