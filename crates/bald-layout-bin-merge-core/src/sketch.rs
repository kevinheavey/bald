//! Distinct-fragment sketches filled while the merge scan hashes each
//! fragment, so the giant-link dedup can size its tables without a second
//! pass over every fragment record.
use bald_par::{Mutex, Once};
use std::sync::atomic::{AtomicBool, Ordering};

use crate::{LARGE_MERGE_SHARDS, shard_of};
use bald_cardinality::{AtomicSketches, Cardinality};

const NAMES: usize = 8;

/// Sample by content so each distinct fragment has the same chance to
/// contribute, however many times it occurs. The shard uses bits 32..37,
/// independent of these six high bits. Only the capacity hint is sampled.
const SAMPLE_SHIFT: u32 = 6;

#[inline]
fn sampled(hash: u64) -> bool {
    hash >> (u64::BITS - SAMPLE_SHIFT) == 0
}

/// Allow space for the unsampled fragments too. A skewed sample must
/// not make a single table reserve more entries than the average shard
/// holds across all names. Tables grow on demand, even from no samples.
pub fn sampled_capacity(sketch: &Cardinality, fragments: usize) -> usize {
    sketch.capacity().saturating_mul(1 << SAMPLE_SHIFT).min(fragments / LARGE_MERGE_SHARDS)
}

/// A sample per output name and content shard.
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
        if !sampled(hash) {
            return;
        }
        let set = slot * LARGE_MERGE_SHARDS + shard_of::<LARGE_MERGE_SHARDS>(hash);
        self.sketches.insert(set, hash);
    }

    /// Some fragments reached dedup outside the sampling pass (a cached scan,
    /// for instance), so the sketches would underestimate.
    pub fn mark_incomplete(&self) {
        self.complete.store(false, Ordering::Relaxed);
    }

    /// The finished samples, if the whole scan participated.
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
