//! A table from hashes to byte strings for `bald-pdb-index`'s
//! `first_occurrences`, and its walk's prefetching.
//!
//! Every candidate costs scattered reads: its entry, its home slot and the
//! bytes of the record there. One after another they made deduplication
//! the largest part of the global records beside a busy build (ty_test 97
//! ms alone, 2.1 s beside saturated memory bandwidth). So the table is sized
//! for its whole shard (it never regrows), its slots hold the hash, the
//! owner and the owner's bytes, and the walk prefetches each read a few
//! candidates ahead.

use bald_parallel_write::prefetch_read;

const EMPTY: u32 = u32::MAX;

/// Open addressing with linear probing, at most two thirds full.
pub struct Slots<'a> {
    slots: Vec<(u64, u32, &'a [u8])>,
    mask: usize,
    shift: u32,
}

impl<'a> Slots<'a> {
    /// Room for `len` entries: the table never grows.
    #[inline]
    pub fn with_capacity(len: usize) -> Self {
        let size = (len + len / 2).next_power_of_two().max(16);
        Self { slots: vec![(0, EMPTY, &[]); size], mask: size - 1, shift: 64 - size.trailing_zeros() }
    }

    /// Fibonacci hashing of all 64 bits: the shards take bits 40-45.
    #[inline]
    fn home(&self, hash: u64) -> usize {
        (hash.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize
    }

    /// The owner entered with this hash whose bytes `equal` accepts.
    #[inline]
    pub fn find(&self, hash: u64, equal: impl Fn(&[u8]) -> bool) -> Option<u32> {
        let mut at = self.home(hash);
        loop {
            let (key, owner, bytes) = self.slots[at];
            if owner == EMPTY {
                return None;
            }
            if key == hash && equal(bytes) {
                return Some(owner);
            }
            at = (at + 1) & self.mask;
        }
    }

    /// Enter an owner [`Slots::find`] did not find; it is returned.
    #[inline]
    pub fn insert(&mut self, hash: u64, owner: u32, bytes: &'a [u8]) -> u32 {
        debug_assert!(owner != EMPTY);
        let mut at = self.home(hash);
        while self.slots[at].1 != EMPTY {
            at = (at + 1) & self.mask;
        }
        self.slots[at] = (hash, owner, bytes);
        owner
    }
}

/// Before visiting `order[k]`: fetch the candidate 16 ahead, the home slot
/// and bytes of the one 8 ahead, and the bytes in the home slot of the one
/// 4 ahead, so each arrives by its turn.
#[inline(always)]
pub fn prefetch_ahead(slots: &Slots<'_>, candidates: &[(u64, &[u8])], order: &[u32], k: usize) {
    if let Some(&ahead) = order.get(k + 16) {
        prefetch_read(&candidates[ahead as usize]);
    }
    if let Some(&ahead) = order.get(k + 8) {
        let (hash, bytes) = candidates[ahead as usize];
        prefetch_read(&slots.slots[slots.home(hash)]);
        prefetch_read(bytes);
    }
    if let Some(&ahead) = order.get(k + 4) {
        let (_, owner, bytes) = slots.slots[slots.home(candidates[ahead as usize].0)];
        if owner != EMPTY {
            prefetch_read(bytes);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Slots, prefetch_ahead};

    #[test]
    fn finds_equal_bytes_under_colliding_hashes() {
        let records: Vec<[u8; 4]> = (0..1000u32).map(u32::to_le_bytes).collect();
        let candidates: Vec<(u64, &[u8])> = records.iter().map(|r| (u64::from(r[0] % 7), r.as_slice())).collect();
        let order: Vec<u32> = (0..1000).collect();
        let mut slots = Slots::with_capacity(1000);
        for (k, &(hash, bytes)) in candidates.iter().enumerate() {
            prefetch_ahead(&slots, &candidates, &order, k);
            assert_eq!(slots.find(hash, |owned| owned == bytes), None);
            assert_eq!(slots.insert(hash, k as u32, bytes), k as u32);
        }
        for (k, &(hash, bytes)) in candidates.iter().enumerate() {
            assert_eq!(slots.find(hash, |owned| owned == bytes), Some(k as u32));
        }
        assert_eq!(slots.find(3, |_| false), None);
    }
}
