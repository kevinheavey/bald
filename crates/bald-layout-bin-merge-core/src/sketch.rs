//! Distinct-fragment sketches filled while the merge scan hashes each
//! fragment, so the giant-link dedup can size its tables without a second
//! pass over every fragment record.
use bald_par::{Mutex, Once};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::{LARGE_MERGE_SHARDS, shard_of};
use bald_cardinality::{AtomicSketches, Cardinality};

const NAMES: usize = 8;

/// Per output name and content shard, the estimate dedup would compute.
pub type NameEstimates<'link> = Vec<(&'link [u8], Vec<Cardinality>)>;

pub struct ScanSketches<'link> {
    names: [Once<&'link [u8]>; NAMES],
    adding: Mutex<()>,
    sketches: AtomicSketches,
    complete: AtomicBool,
}

impl Default for ScanSketches<'_> {
    fn default() -> Self {
        Self {
            names: Default::default(),
            adding: Mutex::new(()),
            sketches: AtomicSketches::new(NAMES * LARGE_MERGE_SHARDS),
            complete: AtomicBool::new(true),
        }
    }
}

impl<'link> ScanSketches<'link> {
    /// The sketch slot of a canonical output name. Past the slot limit the
    /// sketches are incomplete and dedup estimates with its own pass.
    pub fn slot(&self, name: &'link [u8]) -> Option<usize> {
        let find =
            || self.names.iter().map_while(Once::get).position(|&known| std::ptr::eq(known, name) || known == name);
        if let Some(slot) = find() {
            return Some(slot);
        }
        self.adding.with(|_| {
            if let Some(slot) = find() {
                return Some(slot);
            }
            let Some(slot) = self.names.iter().position(|n| n.get().is_none()) else {
                self.mark_incomplete();
                return None;
            };
            let _ = self.names[slot].set(name);
            Some(slot)
        })
    }

    #[inline]
    pub fn insert(&self, slot: usize, hash: u64) {
        let set = slot * LARGE_MERGE_SHARDS + shard_of::<LARGE_MERGE_SHARDS>(hash);
        self.sketches.insert(set, hash);
    }

    /// Some fragments reached dedup without passing an insert (a cached scan,
    /// for instance), so the sketches would underestimate.
    pub fn mark_incomplete(&self) {
        self.complete.store(false, Ordering::Relaxed);
    }

    /// The finished estimates, if every scanned fragment was inserted.
    pub fn estimates(&self) -> Option<NameEstimates<'link>> {
        if !self.complete.load(Ordering::Relaxed) {
            return None;
        }
        Some(
            self.names
                .iter()
                .map_while(Once::get)
                .enumerate()
                .map(|(slot, &name)| {
                    let start = slot * LARGE_MERGE_SHARDS;
                    let shards = (start..start + LARGE_MERGE_SHARDS).map(|set| self.sketches.snapshot(set)).collect();
                    (name, shards)
                })
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::ScanSketches;
    use crate::{LARGE_MERGE_SHARDS, shard_of};
    use bald_cardinality::Cardinality;
    #[test]
    fn sketches_match_per_shard_estimates() {
        let sketches = ScanSketches::default();
        let names: [&[u8]; 2] = [b".debug_str", b".rodata.str1.1"];
        let mut expected = vec![vec![Cardinality::default(); LARGE_MERGE_SHARDS]; 2];
        for value in 0..50_000u64 {
            let hash = value.wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let slot = sketches.slot(names[value as usize % 2]).unwrap();
            sketches.insert(slot, hash);
            expected[slot][shard_of::<LARGE_MERGE_SHARDS>(hash)].insert(hash);
        }
        let estimates = sketches.estimates().unwrap();
        assert_eq!(estimates.len(), 2);
        for (slot, (name, shards)) in estimates.iter().enumerate() {
            assert_eq!(*name, names[slot]);
            for (got, want) in shards.iter().zip(&expected[slot]) {
                assert_eq!(got.capacity(), want.capacity());
            }
        }
        sketches.mark_incomplete();
        assert!(sketches.estimates().is_none());
    }
}
