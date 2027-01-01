#![forbid(unsafe_code)]

//! The lookup accelerator of a merge fragment map: for each 64-byte window
//! of the input section, the index of the last fragment starting at or
//! before the window's first byte.

use bald_input_storage::LinkStorage;

/// Bucket granularity for `FragMap`'s lookup accelerator (64-byte windows).
/// Smaller windows shorten lookups but cost more to build. The multi-workload
/// sweep behind this choice is retained in clanker-docs/performance-notes.md.
pub const FRAG_BUCKET_SHIFT: u32 = 6;

/// Compact maps store one u32 base per this many u16 fine slots.
pub const BLOCK_BUCKETS: usize = 256;

/// The compact form borrows both tables. The slices keep their alignment,
/// element type and length across the handoff from the builder.
#[derive(Clone, Copy)]
pub struct PreparedOffsetMap<'link>(Slots<'link>);

#[derive(Clone, Copy)]
enum Slots<'link> {
    Wide(&'link [u32]),
    Compact { fine: &'link [u16], coarse: &'link [u32] },
}

impl<'link> PreparedOffsetMap<'link> {
    pub const EMPTY: Self = Self::wide(&[]);

    pub const fn wide(slots: &'link [u32]) -> Self {
        Self(Slots::Wide(slots))
    }

    pub fn compact(fine: &'link [u16], coarse: &'link [u32]) -> Self {
        assert_eq!(coarse.len(), fine.len().div_ceil(BLOCK_BUCKETS));
        Self(Slots::Compact { fine, coarse })
    }

    /// Hint for an exact start lookup. The caller checks the candidate
    /// against its table. A miss can go straight to the ordinary walk.
    /// With at most 65,536 starts plus the end marker the compact
    /// builder uses only zero bases, so the fine index suffices.
    #[inline(always)]
    pub fn candidate(&self, bucket: usize, starts_with_end: usize) -> Option<usize> {
        match self.0 {
            Slots::Wide(slots) => Some(*slots.get(bucket)? as usize),
            Slots::Compact { fine, coarse } => {
                let b = *fine.get(bucket)? as usize;
                if starts_with_end <= 65_537 { Some(b) } else { Some(coarse[bucket / BLOCK_BUCKETS] as usize + b) }
            }
        }
    }

    /// Start the forward walk in the last bucket for offsets past the radix.
    #[inline(always)]
    pub fn start(&self, bucket: usize) -> Option<usize> {
        match self.0 {
            Slots::Wide(slots) => {
                let last = slots.len().checked_sub(1)?;
                Some(slots[bucket.min(last)] as usize)
            }
            Slots::Compact { fine, coarse } => {
                let b = bucket.min(fine.len().checked_sub(1)?);
                Some(coarse[b / BLOCK_BUCKETS] as usize + fine[b] as usize)
            }
        }
    }

    #[inline]
    pub fn slots(self) -> &'link [u8] {
        match self.0 {
            Slots::Wide(slots) => bytemuck::cast_slice(slots),
            Slots::Compact { fine, .. } => bytemuck::cast_slice(fine),
        }
    }

    pub fn block_bases(self) -> Option<&'link [u32]> {
        match self.0 {
            Slots::Wide(_) => None,
            Slots::Compact { coarse, .. } => Some(coarse),
        }
    }
}

/// Builds the radix from fragment start offsets supplied in order, during
/// the pass that produces them, instead of a second pass over the table.
pub struct OrderedRadix {
    compact: bool,
    fine: Vec<u16>,
    coarse: Vec<u32>,
    wide: Vec<u32>,
    base: u32,
    next_bucket: usize,
    last: Option<(u32, u32)>,
}

impl OrderedRadix {
    pub fn new(compact: bool, fragments: usize) -> Self {
        // Debug strings average a few dozen bytes: about one bucket per
        // fragment, so reserve that and let rare outliers grow.
        let (fine, coarse, wide) = if compact {
            (Vec::with_capacity(fragments), Vec::with_capacity(fragments.div_ceil(BLOCK_BUCKETS)), Vec::new())
        } else {
            (Vec::new(), Vec::new(), Vec::with_capacity(fragments))
        };
        Self { compact, fine, coarse, wide, base: 0, next_bucket: 0, last: None }
    }

    #[inline]
    fn assign(&mut self, fragment: u32) {
        let bucket = self.next_bucket;
        self.next_bucket += 1;
        if !self.compact {
            self.wide.push(fragment);
            return;
        }
        if bucket.is_multiple_of(BLOCK_BUCKETS) {
            self.base = fragment;
            self.coarse.push(fragment);
        }
        // A block spans 256 64-byte buckets; fragments start at distinct
        // offsets, so at most 16,384 of them start within one block.
        debug_assert!(fragment - self.base <= u32::from(u16::MAX));
        self.fine.push((fragment - self.base) as u16);
    }

    /// Fragment `fragment` starts at `in_off`; calls come in fragment order
    /// with strictly increasing offsets, the first at offset zero.
    #[inline]
    pub fn push(&mut self, fragment: u32, in_off: u32) {
        if let Some((previous, _)) = self.last {
            // Every bucket starting before this fragment belongs to the
            // previous one.
            while ((self.next_bucket as u64) << FRAG_BUCKET_SHIFT) < u64::from(in_off) {
                self.assign(previous);
            }
        }
        self.last = Some((fragment, in_off));
    }

    #[inline(always)]
    fn complete(&mut self, last: u32, in_off: u32) {
        // Buckets up to the last fragment's own, as the table builder does.
        while self.next_bucket <= (in_off >> FRAG_BUCKET_SHIFT) as usize {
            self.assign(last);
        }
    }

    pub fn finish<'link>(mut self, storage: &'link LinkStorage) -> PreparedOffsetMap<'link> {
        if let Some((last, in_off)) = self.last {
            self.complete(last, in_off);
        }
        self.retain(storage)
    }

    fn retain(self, storage: &LinkStorage) -> PreparedOffsetMap<'_> {
        if self.compact {
            let fine = storage.retain(self.fine).as_slice();
            let coarse = storage.retain(self.coarse).as_slice();
            PreparedOffsetMap::compact(fine, coarse)
        } else {
            PreparedOffsetMap::wide(storage.retain(self.wide).as_slice())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive(starts: &[u32]) -> Vec<u32> {
        let buckets = (starts[starts.len() - 1] >> FRAG_BUCKET_SHIFT) as usize + 1;
        (0..buckets)
            .map(|b| {
                let floor = (b as u32) << FRAG_BUCKET_SHIFT;
                (starts.partition_point(|&s| s <= floor) - 1) as u32
            })
            .collect()
    }

    fn decode(map: PreparedOffsetMap<'_>) -> Vec<u32> {
        let n = match map.0 {
            Slots::Wide(slots) => slots.len(),
            Slots::Compact { fine, .. } => fine.len(),
        };
        assert_eq!(map.start(usize::MAX), n.checked_sub(1).and_then(|i| map.start(i)));
        (0..n).map(|b| map.start(b).unwrap() as u32).collect()
    }

    #[test]
    fn ordered_radix_matches_the_definition() {
        let storage = LinkStorage::new();
        let mut seed = 12345u64;
        for case in 0..40 {
            let mut starts = vec![0u32];
            for _ in 0..(case * 37 + 1) {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let step = match (seed >> 40) % 5 {
                    0 => 1 + (seed >> 20) as u32 % 3,
                    1 => 64,
                    2 => 200 + (seed >> 20) as u32 % 700,
                    _ => 1 + (seed >> 20) as u32 % 90,
                };
                starts.push(starts[starts.len() - 1] + step);
            }
            for compact in [false, true] {
                let mut radix = OrderedRadix::new(compact, starts.len());
                for (fragment, &start) in starts.iter().enumerate() {
                    radix.push(fragment as u32, start);
                }
                assert_eq!(decode(radix.finish(&storage)), naive(&starts), "case {case}");
            }
        }
    }

    #[test]
    fn fills_cross_windows_and_compact_blocks_without_changing_bases() {
        let mut dense: Vec<u32> = (0..32769).collect();
        dense.extend([32770, 32799, 32800, 32801, 1 << 20, (1 << 20) + 1]);
        for starts in [
            Vec::new(),
            vec![0],
            vec![0, 1, 63, 64, 65, 127, 128, 129],
            vec![0, 16383, 16384, 16385, 32768, 32769],
            vec![0, 1 << 20, (1 << 20) + 1, 2 << 20],
            dense,
        ] {
            let expected = if starts.is_empty() { Vec::new() } else { naive(&starts) };
            for compact in [false, true] {
                let storage = LinkStorage::new();
                let mut builder = OrderedRadix::new(compact, starts.len());
                for (i, &start) in starts.iter().enumerate() {
                    builder.push(i as u32, start);
                }
                let map = builder.finish(&storage);
                assert_eq!(decode(map), expected);
                if compact && !expected.is_empty() {
                    let fine: &[u16] = bytemuck::cast_slice(map.slots());
                    for (actual, values) in fine.chunks(BLOCK_BUCKETS).zip(expected.chunks(BLOCK_BUCKETS)) {
                        let base = values[0];
                        assert!(actual.iter().zip(values).all(|(&a, &v)| u32::from(a) == v - base));
                    }
                }
            }
        }
    }
}
