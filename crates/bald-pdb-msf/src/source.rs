//! A PDB's large streams read with positional reads rather than through
//! its map. Pages read through a map join the process's working set, and
//! unmapping a 1 GiB PDB a patch read so cost tens of milliseconds, for
//! every page. The hashes of the pages read stand in for them when
//! `write_back` compares what it writes with the file.
use std::fs::File;
use std::sync::OnceLock;

pub(crate) struct Source<'a> {
    reads: bald_parallel_reads::ParallelReads<'a>,
    /// Each page's hash, once a positional read has seen all of it.
    hashes: Box<[OnceLock<u128>]>,
}

impl<'a> Source<'a> {
    pub(crate) fn new(file: &'a File, pages: usize) -> Self {
        let reads = bald_parallel_reads::ParallelReads::new(file);
        Self { reads, hashes: (0..pages).map(|_| OnceLock::new()).collect() }
    }

    /// Fill `out` from `at`.
    pub(crate) fn read(&self, at: u64, out: &mut [u8]) -> std::io::Result<()> {
        self.reads.read_exact_at(out, at)
    }

    /// Remember the hash of `page`, whose whole bytes `bytes` are.
    pub(crate) fn note(&self, page: usize, bytes: &[u8]) {
        if let Some(slot) = self.hashes.get(page) {
            let _ = slot.set(hash(bytes, bytes.len()));
        }
    }

    /// Whether `page` holds `chunk` and then zeros, to its `size` bytes, if
    /// its hash is known.
    pub(crate) fn same(&self, page: usize, chunk: &[u8], size: usize) -> Option<bool> {
        let known = self.hashes.get(page)?.get()?;
        Some(hash(chunk, size) == *known)
    }
}

/// The hash of `bytes` followed by zeros up to `size` bytes.
fn hash(bytes: &[u8], size: usize) -> u128 {
    if bytes.len() >= size {
        return twox_hash::XxHash3_128::oneshot_with_seed(0, bytes);
    }
    // A stream's last, partial page: at most one per stream.
    let mut page = vec![0; size];
    page[..bytes.len()].copy_from_slice(bytes);
    twox_hash::XxHash3_128::oneshot_with_seed(0, &page)
}
