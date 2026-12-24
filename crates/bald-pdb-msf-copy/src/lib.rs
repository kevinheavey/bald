#![forbid(unsafe_code)]

//! Copying streams to their blocks in a PDB's file.

use bald_pdb_msf_write::write::copy_stream;
use rayon::prelude::*;

pub type Digest = [u8; 16];

pub fn digest(bytes: &[u8]) -> Digest {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}

/// The blocks to a part, which one worker copies and hashes.
pub const PART: usize = 128;

/// A part to copy: its blocks, and the file's bytes from the first of them.
pub struct Job<'a, 'o> {
    part: &'a [u8],
    blocks: &'a [u32],
    out: &'o mut [u8],
    hashed: bool,
    /// Set once copied, if it is to be hashed.
    pub digest: Option<Digest>,
}

impl Job<'_, '_> {
    pub fn bytes(&self) -> usize {
        self.part.len()
    }

    pub fn copy(&mut self, block_size: usize) {
        copy_stream(self.out, self.part, self.blocks, self.blocks[0], block_size);
        self.digest = self.hashed.then(|| digest(self.part));
    }
}

/// The jobs that copy `parts`, whose blocks ascend. Each one's whole span is
/// split from the unused tail of `out`, including any reserved
/// free-page-map blocks, which the copy skips. `out` starts at byte `base`
/// of the file.
pub fn jobs<'a, 'o>(
    parts: impl Iterator<Item = (&'a [u8], &'a [u32])>,
    out: &'o mut [u8],
    base: usize,
    block_size: usize,
    hashed: bool,
) -> Vec<Job<'a, 'o>> {
    let mut rest = out;
    let mut offset = base;
    parts
        .map(|(part, blocks)| {
            let start = blocks[0] as usize * block_size;
            let end = (blocks[blocks.len() - 1] as usize + 1) * block_size;
            let span = rest.split_off_mut(..end - offset).expect("a part lies inside the file");
            let out = &mut span[start - offset..];
            offset = end;
            Job { part, blocks, out, hashed, digest: None }
        })
        .collect()
}

/// How many workers copy to a file's mapped pages.
pub fn writers() -> usize {
    // Bound mapped-page fault concurrency. On Windows, more writers
    // can spend substantially more CPU time contending in the
    // kernel; a 9950X (32 threads) copies Debug clang's 1.1 GB PDB
    // fastest with 8, and a 7700X (16) O3DE's 1.2 GB one with 8,
    // not 4. Writers take contiguous grains, eight per writer, as
    // they finish rather than one equal byte share each: a share
    // whose pages fault slowly (in Chromium's 6.8 GB PDB) left two
    // writers copying alone for half the write. Grains, not single
    // jobs, keep each writer's faults in its own page tables:
    // interleaved 1 MiB jobs slowed Clang's write by half. On Linux 6.8
    // (ext4), a 2.3 GB PDB took 382 ms with 8 writers, 535 with 4 and
    // 652 with 24.
    (rayon::current_num_threads() / 2).clamp(4, 8)
}

/// Copy `jobs`, to a file's mapped pages.
pub fn copy_jobs(par: &bald_par::Par, jobs: &mut [Job<'_, '_>], block_size: usize) {
    let writers = writers();
    let grains = balanced_batches(jobs.iter().map(Job::bytes), writers * 8);
    write_batches(par, jobs, grains, writers, |job| job.copy(block_size));
}

// Claim disjoint batches in order. Release the lock before faulting in
// or copying any bytes, so each writer can make progress independently.
fn write_batches<T: Send>(
    par: &bald_par::Par,
    mut jobs: &mut [T],
    grains: Vec<std::ops::Range<usize>>,
    writers: usize,
    write: impl Fn(&mut T) + Sync,
) {
    let queue = bald_par::Mutex::new(
        grains
            .into_iter()
            .map(move |grain| jobs.split_off_mut(..grain.len()).expect("batches partition all stream jobs")),
    );
    par.into_iter(0..writers).for_each(|_| {
        while let Some(batch) = queue.with(Iterator::next) {
            batch.iter_mut().for_each(&write);
        }
    });
}

/// Partition contiguous jobs by payload bytes, rather than job count: module
/// streams vary from a handful of bytes to hundreds of full-size chunks.
pub fn balanced_batches(sizes: impl Iterator<Item = usize> + Clone, count: usize) -> Vec<std::ops::Range<usize>> {
    let total: usize = sizes.clone().sum();
    let mut batches = Vec::with_capacity(count);
    let mut bytes = 0;
    let mut start = 0;
    let mut end = 0;
    for size in sizes {
        bytes += size;
        end += 1;
        if batches.len() + 1 < count && bytes >= total / count * (batches.len() + 1) {
            batches.push(start..end);
            start = end;
        }
    }
    if start < end {
        batches.push(start..end);
    }
    batches
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limited_writers_claim_each_job_once() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for len in [0, 1, 7, 1025] {
                let mut jobs = vec![0; len];
                let grains = balanced_batches((0..len).map(|i| 1 + i % 31), 32);
                write_batches(par, &mut jobs, grains, 4, |count| *count += 1);
                assert_eq!(jobs, vec![1; len]);
            }
        });
    }

    #[test]
    fn writer_batches_balance_skewed_stream_sizes() {
        let sizes = [vec![1; 100], vec![100; 100], vec![7; 500]].concat();
        let batches = balanced_batches(sizes.iter().copied(), 4);
        assert_eq!(batches.len(), 4);
        assert_eq!(batches.first().unwrap().start, 0);
        assert_eq!(batches.last().unwrap().end, sizes.len());
        let target = sizes.iter().sum::<usize>() / 4;
        for (i, batch) in batches.iter().enumerate() {
            let size: usize = sizes[batch.clone()].iter().sum();
            assert!(size.abs_diff(target) <= 100);
            if i > 0 {
                assert_eq!(batches[i - 1].end, batch.start);
            }
        }
        assert!(balanced_batches(std::iter::empty(), 4).is_empty());
        assert_eq!(balanced_batches([2].into_iter(), 4), vec![0..1]);
    }
}
