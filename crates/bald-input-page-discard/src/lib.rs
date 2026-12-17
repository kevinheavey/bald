//! Dropping a link's read-only input pages once nothing reads them again.
#![cfg(target_os = "linux")]

use bald_memory_advice::pages::input_discard_chunks;
use memmap2::Mmap;
use std::marker::PhantomData;
use std::sync::atomic::Ordering;

/// Page-aligned runs of one link's retained read-only file mappings.
/// Adjacent files can share one system call. The borrow keeps every
/// contributing mapping alive until all discard workers have joined.
#[derive(Default)]
pub struct InputPages<'link> {
    chunks: Vec<(usize, usize)>,
    mapped_bytes: usize,
    retained: PhantomData<&'link Mmap>,
}

impl<'link> InputPages<'link> {
    /// Plan a parallel discard only when it can beat ordinary teardown.
    ///
    /// # Safety
    /// The mappings must be read-only files whose contents are unchanged
    /// by a refault. Anonymous or privately modified pages can lose data.
    pub unsafe fn from_shards(shards: &[bald_par::Mutex<Vec<&'link Mmap>>]) -> Self {
        let mut mappings = Vec::new();
        for shard in shards {
            shard.with(|mapped| mappings.extend_from_slice(mapped));
        }
        // Below this scale, extra madvise calls and worker startup can cost more than the ordinary teardown they replace.
        let mapped_bytes = mappings.iter().fold(0usize, |n, map| n.saturating_add(map.len()));
        if mapped_bytes < 256 << 20 {
            return Self::default();
        }
        // A file's partial last page belongs to its mapping too. Combine adjacent owned mappings before advising them, so the kernel can
        // batch page-table teardown and TLB invalidation across input files.
        // Thousands of separate calls slowed compact-host no-fork exits.
        let page = bald_memory_advice::pages::page_size();
        let ranges = mappings.iter().map(|map| (map.as_ptr() as usize, map.len())).collect();
        let chunks = input_discard_chunks(ranges, page);
        Self { chunks, mapped_bytes, retained: PhantomData }
    }

    pub fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    /// The one-shot exit pass owns the link storage until process exit
    /// and combines its input ranges with those of the arenas.
    pub fn into_exit_ranges(self) -> Vec<(usize, usize)> {
        self.chunks
    }

    /// Reuse the link's pool when available and join before returning.
    pub fn discard(&self, par: &bald_par::Par, requested_workers: usize, pool: Option<&rayon::ThreadPool>) {
        let chunks = &self.chunks;
        let mapped_bytes = self.mapped_bytes;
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
}
