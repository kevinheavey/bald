//! Pick the earliest COMDAT group in load order, visiting files in parallel.
//!
//! The table exists only during selection. Every occurrence has a unique
//! ordinal. When an earlier group replaces a winner, mark the old winner
//! immediately. Each group loses at most once and a loser stays a loser.

use std::sync::atomic::{AtomicU8, AtomicU64, Ordering::Relaxed};

use bald_input_types::{ComdatGroup, FileRef, NAME_SHARDS};
use bald_par::Par;
use bald_parallel_write::prefetch_read;
use rayon::prelude::*;

const _: () = assert!(NAME_SHARDS <= 16);
const PROBES: usize = 96;

// A zero hash means vacant. A nonzero hash lasts for the whole election.
// The low bit displaced by that sentinel lives beside the length and shard.
// The upper half of first is the winning ordinal plus one. Its lower half
// contains the tag. A zero first means the tag has yet to be claimed.
#[derive(Default)]
struct Entry {
    hash: AtomicU64,
    first: AtomicU64,
}

struct Election {
    table: Vec<Entry>,
    lost: Vec<AtomicU8>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Action {
    Next,
    Lost,
    Claim,
}

/// Preserve the low bit of the confirmation hash in the tag. The caller
/// checks the shard, length and nonzero rank before packing them.
#[inline]
fn encode(confirm: u64, len: u32, shard: u8, rank: u32) -> (u64, u64) {
    let tag = len << 5 | u32::from(shard) << 1 | (confirm as u32 & 1);
    (confirm | 1, (u64::from(rank) << 32) | u64::from(tag))
}

/// Compare complete tokens only for the same tag. Their order then
/// agrees with the order of the ranks in their high halves.
#[inline]
fn action(seen: u64, token: u64) -> Action {
    if seen == 0 {
        return Action::Claim;
    }
    if seen as u32 != token as u32 {
        return Action::Next;
    }
    if seen < token { Action::Lost } else { Action::Claim }
}

#[inline]
fn displaced(previous: u64) -> usize {
    (previous >> 32) as usize - 1
}

impl Election {
    fn new(par: &Par, count: usize) -> Option<Self> {
        if count == 0 || count >= u32::MAX as usize {
            return None;
        }
        let capacity = count.checked_next_power_of_two()?;
        if capacity > isize::MAX as usize / size_of::<Entry>() {
            return None;
        }
        let table = par.into_iter(0..capacity).map(|_| Entry::default()).collect();
        let lost = par.into_iter(0..count).map(|_| AtomicU8::new(0)).collect();
        Some(Self { table, lost })
    }

    #[inline]
    fn bucket(&self, hash: u64, step: usize) -> &Entry {
        &self.table[(hash as usize).wrapping_add(step) & (self.table.len() - 1)]
    }

    // Only the two atomic words participate in a claim. Even a worker
    // overtaken between the hash and first updates must compete for the
    // tag. A matching hash can never change, and a published tag never
    // changes. No other data is published through this table. Reading the
    // loss flags waits for the parallel walk to finish.
    #[inline]
    fn claim(&self, group: ComdatGroup<'_>, ordinal: usize) -> bool {
        if !group.comdat {
            return true;
        }
        if group.sig_len >= 1 << 27 || group.shard_index() >= NAME_SHARDS {
            return false;
        }
        let (key, token) = encode(group.confirm, group.sig_len, group.shard, (ordinal + 1) as u32);
        for step in 0..PROBES {
            let slot = self.bucket(group.confirm, step);
            let mut hash = slot.hash.load(Relaxed);
            if hash == 0 {
                hash = slot.hash.compare_exchange(0, key, Relaxed, Relaxed).err().unwrap_or(key);
            }
            if hash != key {
                continue;
            }

            let mut seen = slot.first.load(Relaxed);
            loop {
                match action(seen, token) {
                    Action::Next => break,
                    Action::Lost => {
                        self.lost[ordinal].store(1, Relaxed);
                        return true;
                    }
                    Action::Claim => {}
                }
                match slot.first.compare_exchange_weak(seen, token, Relaxed, Relaxed) {
                    Ok(old) => {
                        if old != 0 {
                            self.lost[displaced(old)].store(1, Relaxed);
                        }
                        return true;
                    }
                    Err(other) => seen = other,
                }
            }
        }
        false
    }

    fn file(&self, base: usize, groups: &[ComdatGroup<'_>]) -> bool {
        for (i, &group) in groups.iter().enumerate() {
            if let Some(next) = groups.get(i + 16) {
                prefetch_read(self.bucket(next.confirm, 0));
            }
            if !self.claim(group, base + i) {
                return false;
            }
        }
        true
    }
}

/// Loss flags in load order, indexed by input file and group.
pub struct Selection {
    bases: Vec<usize>,
    lost: Vec<AtomicU8>,
}

impl Selection {
    /// A file's losses in the order of its group sections.
    pub fn file(&self, file: usize, count: usize) -> impl Iterator<Item = bool> + '_ {
        self.lost[self.bases[file]..][..count].iter().map(|flag| flag.load(Relaxed) != 0)
    }
}

/// Use the same order within each file as the stable shard sort. `order`
/// is the permutation from load order to file index, or empty for the
/// identity. On overflow or excessive probing, discard the entire table
/// and let the caller use the ordinary shard walk.
pub fn select(par: &Par, files: &[FileRef<'_>], order: &[usize]) -> Option<Selection> {
    let mut bases = vec![0; files.len()];
    let mut count = 0usize;
    for n in 0..files.len() {
        let fi = if order.is_empty() { n } else { order[n] };
        bases[fi] = count;
        count = count.checked_add(files[fi].comdat_groups.len())?;
    }
    let election = Election::new(par, count)?;
    if !par.iter(files).enumerate().all(|(fi, obj)| election.file(bases[fi], obj.comdat_groups)) {
        return None;
    }
    Some(Selection { bases, lost: election.lost })
}

#[cfg(test)]
mod tests;
