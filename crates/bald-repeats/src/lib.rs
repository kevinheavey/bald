//! Which of many hashes occur more than once, found by all threads at once.
//!
//! Sorting them answers it too, but reads and moves each hash about twenty
//! times, and a search of the sorted hashes misses the cache at every step.
//! A table that the threads share takes one probe to add a hash and one to
//! ask about it.

use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Set in every hash kept, so that none is zero, which marks a free place.
const USED: u64 = 1;
/// Set once the hash was added again.
const REPEATED: u64 = 2;

/// The hashes added so far, less their two low bits: hashes that differ only
/// there count as equal, as other collisions do.
pub struct Hashes {
    places: Vec<AtomicU64>,
}

impl Hashes {
    /// A table for up to `count` hashes.
    pub fn new(par: &bald_par::Par, count: usize) -> Self {
        let places = (2 * count).next_power_of_two();
        Self { places: par.into_iter(0..places).with_min_len(1 << 14).map(|_| AtomicU64::new(0)).collect() }
    }

    /// Add a hash, and return its place, to ask about it later.
    #[inline]
    pub fn add(&self, hash: u64) -> u32 {
        let hash = hash & !REPEATED | USED;
        let mask = self.places.len() - 1;
        // Callers' hashes may be weak in any one part.
        let mut at = (hash.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & mask;
        loop {
            let place = &self.places[at];
            let mut found = place.load(Relaxed);
            if found == 0 {
                match place.compare_exchange(0, hash, Relaxed, Relaxed) {
                    Ok(_) => return at as u32,
                    Err(other) => found = other,
                }
            }
            if found & !REPEATED == hash {
                if found & REPEATED == 0 {
                    place.fetch_or(REPEATED, Relaxed);
                }
                return at as u32;
            }
            at = (at + 1) & mask;
        }
    }

    /// Whether the hash that `add` gave this place was added more than once.
    /// Final when every hash is added.
    #[inline]
    pub fn repeats(&self, place: u32) -> bool {
        self.places[place as usize].load(Relaxed) & REPEATED != 0
    }
}

/// Which of `count` hashes occur more than once.
pub fn repeated(par: &bald_par::Par, count: usize, hash_at: impl Fn(usize) -> u64 + Sync) -> Vec<bool> {
    let hashes = Hashes::new(par, count);
    let places: Vec<u32> = par.into_iter(0..count).map(|index| hashes.add(hash_at(index))).collect();
    par.into_iter(places).map(|place| hashes.repeats(place)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_each_hash_that_occurs_twice() {
        bald_test_support_par::par(|par| {
            for count in [0usize, 1, 2, 3, 1000, 100_000] {
                // Every third hash repeats one a little before it.
                let hash = |index: usize| (if index % 3 == 2 { index - 2 } else { index } as u64) << 40;
                let expected: Vec<bool> = (0..count)
                    .map(|index| {
                        (0..count)
                            .skip(index.saturating_sub(2))
                            .take(5)
                            .any(|other| other != index && hash(other) == hash(index))
                    })
                    .collect();
                assert_eq!(repeated(par, count, hash), expected);
            }
            assert_eq!(repeated(par, 5, |_| 0), [true; 5]);
        });
    }
}
