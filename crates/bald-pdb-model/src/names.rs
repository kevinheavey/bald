//! PDB /names stream serialization.

use crate::{hash_string_v1, push32};
use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use std::num::NonZeroU32;

/// One occupied bucket. Zero denotes a vacant slot, even when the name
/// being hashed is itself empty. Hash the exact bytes written to /names.
#[derive(Clone, Copy)]
pub struct Entry {
    hash: u32,
    offset: NonZeroU32,
}

impl Entry {
    #[inline]
    pub fn new(wire_name: &[u8], offset: NonZeroU32) -> Self {
        Self::hashed(hash_string_v1(wire_name), offset)
    }
    /// The entry of a name whose `hash_string_v1` is `hash`.
    #[inline]
    pub fn hashed(hash: u32, offset: NonZeroU32) -> Self {
        Self { hash, offset }
    }
}

/// Where long runs of occupied buckets end. The hash is a XOR of the name's
/// words, so many names can share one, and each would walk past all others.
#[derive(Default)]
struct Runs {
    /// For each bucket, one more than a later one with no free bucket
    /// between them, or 0.
    past: Vec<u32>,
}

impl Runs {
    /// The first free bucket from `slot` on.
    #[inline]
    fn free(&mut self, buckets: &[u32], mut slot: usize) -> usize {
        for _ in 0..32 {
            if buckets[slot] == 0 {
                return slot;
            }
            slot = (slot + 1) & (buckets.len() - 1);
        }
        self.skip(buckets, slot)
    }

    #[cold]
    fn skip(&mut self, buckets: &[u32], from: usize) -> usize {
        self.past.resize(buckets.len(), 0);
        let next = |past: &[u32], slot: usize| match past[slot] {
            0 => (slot + 1) & (buckets.len() - 1),
            later => later as usize - 1,
        };
        let mut free = from;
        while buckets[free] != 0 {
            free = next(&self.past, free);
        }
        let mut slot = from;
        while slot != free {
            let later = next(&self.past, slot);
            self.past[slot] = free as u32 + 1;
            slot = later;
        }
        free
    }
}

/// Serialize the string buffer and its hash table in the supplied order.
#[inline]
pub fn encode(buffer: &[u8], entries: impl ExactSizeIterator<Item = Entry>) -> Result<Vec<u8>> {
    let count = entries.len();
    let requested = count.checked_mul(2).context("PDB name-bucket count overflows usize")?.max(1);
    let capacity = requested.checked_next_power_of_two().context("PDB name-bucket capacity overflows usize")?;
    let mut buckets = vec![0u32; capacity];
    let mut runs = Runs::default();
    for Entry { hash, offset } in entries {
        let slot = usize::try_from(hash).map_err(|e| int_context(e, "PDB name hash exceeds usize"))? & (capacity - 1);
        let slot = runs.free(&buckets, slot);
        buckets[slot] = offset.get();
    }

    let mut out = Vec::new();
    push32(&mut out, 0xeffe_effe);
    push32(&mut out, 1);
    push32(&mut out, u32::try_from(buffer.len()).map_err(|e| int_context(e, "PDB name buffer exceeds 4 GiB"))?);
    out.extend_from_slice(buffer);
    push32(&mut out, u32::try_from(capacity).map_err(|e| int_context(e, "PDB name-bucket count exceeds u32"))?);
    for bucket in buckets {
        push32(&mut out, bucket);
    }
    let count = count + 1; // Include the empty string.
    push32(&mut out, u32::try_from(count).map_err(|e| int_context(e, "PDB name count exceeds u32"))?);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Entry, encode};
    use std::num::NonZeroU32;

    fn check(hashes: &[u32]) {
        let entries = hashes.iter().enumerate();
        let entries = entries.map(|(at, &hash)| Entry::hashed(hash, NonZeroU32::new(at as u32 + 1).unwrap()));
        let out = encode(b"\0", entries).unwrap();
        let mut buckets = vec![0u32; (hashes.len() * 2).max(1).next_power_of_two()];
        for (at, &hash) in hashes.iter().enumerate() {
            let mut slot = hash as usize % buckets.len();
            while buckets[slot] != 0 {
                slot = (slot + 1) % buckets.len();
            }
            buckets[slot] = at as u32 + 1;
        }
        let written: Vec<_> =
            out[17..out.len() - 4].as_chunks().0.iter().map(|&word| u32::from_le_bytes(word)).collect();
        assert_eq!(written, buckets);
    }

    #[test]
    fn long_runs_give_each_name_the_first_free_bucket() {
        let mut state = 7u32;
        let mut next = || {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            state >> 8
        };
        for (count, spread) in
            [(0, 1), (1, 1), (40, 1), (3000, 1), (3000, 2), (3000, 70), (3000, 3000), (3000, 1 << 20)]
        {
            check(&(0..count).map(|_| next() % spread).collect::<Vec<_>>());
            // Runs that go on from the last bucket to the first.
            check(&(0..count).map(|_| (next() % spread).wrapping_sub(20)).collect::<Vec<_>>());
        }
    }

    #[test]
    fn a_million_names_of_one_hash() {
        let start = std::time::Instant::now();
        let entries = (0..1_000_000u32).map(|at| Entry::hashed(5, NonZeroU32::new(at + 1).unwrap()));
        encode(b"\0", entries).unwrap();
        assert!(start.elapsed().as_secs() < 10);
    }
}
