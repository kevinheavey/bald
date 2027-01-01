#![forbid(unsafe_code)]

//! Where each fragment of a merged string section went, in half the space of
//! a full fragment table.
//!
//! A relocation only asks where an input offset landed. The strings of a
//! section lie end to end, so where each one starts, here and in the output,
//! answers that. A large debug link has a hundred million of them, and each
//! lookup walks a few neighbours: eight bytes each instead of sixteen halve
//! the memory to fill and the cache lines to read.

use bald_input_storage::LinkStorage;
use bald_merge_radix::{FRAG_BUCKET_SHIFT, OrderedRadix, PreparedOffsetMap};

/// A merged string table in input order. A sequential consumer can
/// stop at any fragment without allocating the random-access index.
pub trait StringTable<'link>: Send + Sync {
    /// Build or reuse the index for this table.
    fn index(&self) -> FragStarts<'link>;

    /// Visit each string's input and output offsets, stopping when
    /// the visitor returns false. Omit the label following the last string.
    fn visit(&self, visitor: &mut dyn FnMut(u32, u32) -> bool);
}

/// One fragment's first byte in its input section and in the output section.
#[derive(Clone, Copy, Debug, Eq, PartialEq, bytemuck::Zeroable)]
pub struct FragStart {
    pub in_off: u32,
    pub out_off: u32,
}

/// A section's fragments in input order, then an entry for the end of the
/// last one.
#[derive(Clone, Copy)]
pub struct FragStarts<'link> {
    starts: &'link [FragStart],
    radix: PreparedOffsetMap<'link>,
}

// The last start can round up to one beyond the last indexed bucket.
// Both widths leave room for a final store there, outside the index.
fn direct_len(starts: &[FragStart]) -> usize {
    if starts.is_empty() {
        return 0;
    }
    let last = starts[starts.len() - 1];
    (last.in_off >> FRAG_BUCKET_SHIFT) as usize + 1
}

// Cover the common widths with one fixed-size fill. In the compact
// table these eight buckets take a single 16-byte store on x86-64.
const RUN: usize = 8;

// Each start takes over at the first bucket boundary at or past it.
// The next fragment overwrites any excess. Only a gap longer than
// RUN leaves a hole for the preceding fragment to fill.
#[inline]
fn direct<T: Copy>(starts: &[FragStart], slots: &mut [T], index: impl Fn(usize) -> T) {
    let mut next = 0;
    let mut i = 0;
    while i < starts.len() {
        let s = starts[i];
        let at = u64::from(s.in_off).div_ceil(1 << FRAG_BUCKET_SHIFT) as usize;
        while next < at {
            slots[next] = index(i - 1);
            next += 1;
        }
        let end = at + RUN;
        slots[at..end].fill(index(i));
        next = end;
        i += 1;
    }
}

fn wide<'link>(storage: &'link LinkStorage, starts: &[FragStart]) -> PreparedOffsetMap<'link> {
    let len = direct_len(starts);
    let slots = storage.slice_zeroed(len + RUN);
    direct(starts, slots, |i| i as u32);
    PreparedOffsetMap::wide(&slots[..len])
}

// When every index fits in a fine slot, the bases can all stay zero.
// Keep the usual compact lookup and omit the per-bucket base calculation.
fn narrow<'link>(storage: &'link LinkStorage, starts: &[FragStart]) -> PreparedOffsetMap<'link> {
    let len = direct_len(starts);
    let slots = storage.slice_zeroed(len + RUN);
    direct(starts, slots, |i| i as u16);
    let bases = storage.slice_zeroed(len.div_ceil(bald_merge_radix::BLOCK_BUCKETS));
    PreparedOffsetMap::compact(&slots[..len], bases)
}

// Keep the end slot in the iteration so an extra fragment also trips
// the count check. Build a running index only when the bases can change.
#[inline]
fn collect(
    storage: &LinkStorage,
    count: usize,
    mut fragments: impl Iterator<Item = (u32, u32)>,
    mut compact: Option<OrderedRadix>,
) -> (&[FragStart], Option<OrderedRadix>) {
    let starts = storage.slice_zeroed::<FragStart>(count + 1);
    let mut end = FragStart { in_off: 0, out_off: 0 };
    let mut filled = 0;
    for slot in starts.iter_mut() {
        let Some((len, out_off)) = fragments.next() else { break };
        *slot = FragStart { in_off: end.in_off, out_off };
        if let Some(radix) = &mut compact {
            radix.push(filled as u32, end.in_off);
        }
        end = FragStart { in_off: end.in_off + len, out_off: out_off.wrapping_add(len) };
        filled += 1;
    }
    assert_eq!(filled, count, "fragment count changed");
    starts[count] = end;
    (starts, compact)
}

impl<'link> FragStarts<'link> {
    /// Lay out `count` fragments given in input order, each by its nonzero
    /// length and output offset, from input offset zero.
    pub fn build(
        storage: &'link LinkStorage,
        compact_radix: bool,
        count: usize,
        fragments: impl Iterator<Item = (u32, u32)>,
    ) -> Self {
        // The end marker is not indexed. With 65,536 starts the last is 65,535.
        let small = compact_radix && count <= 65_536;
        let compact = if compact_radix && !small { Some(OrderedRadix::new(true, count)) } else { None };
        let (starts, compact) = collect(storage, count, fragments, compact);
        let radix = match compact {
            Some(radix) => radix.finish(storage),
            None if small => narrow(storage, &starts[..count]),
            None => wide(storage, &starts[..count]),
        };
        Self { starts, radix }
    }

    // On large debug links the target is usually one to three starts
    // beyond the radix entry. Count the starts we can skip with independent
    // comparisons. Leave the end label and longer runs to the ordinary walk.
    #[inline(always)]
    fn first_candidate(&self, in_off: u64) -> Option<usize> {
        let first = self.radix.start((in_off >> FRAG_BUCKET_SHIFT) as usize)?;
        let rest = self.starts.get(first..)?;
        if rest.len() <= 4 {
            return Some(first);
        }
        let skip = usize::from(u64::from(rest[1].in_off) <= in_off)
            + usize::from(u64::from(rest[2].in_off) <= in_off)
            + usize::from(u64::from(rest[3].in_off) <= in_off);
        Some(first + skip)
    }

    /// The output offset of input offset `in_off`, which may be the end of
    /// the last fragment but no later.
    #[inline(always)]
    pub fn map_offset(&self, in_off: u64) -> Option<u64> {
        let first = self.first_candidate(in_off)?;
        let rest = self.starts.get(first..)?;
        for (fragment, next) in rest.iter().zip(rest.get(1..)?) {
            if u64::from(next.in_off) > in_off {
                return Some(u64::from(fragment.out_off) + in_off.checked_sub(u64::from(fragment.in_off))?);
            }
        }
        // Even if the last fragment was deduplicated to an earlier offset in
        // the output, its end label follows that copy.
        rest.last().filter(|end| u64::from(end.in_off) == in_off).map(|end| u64::from(end.out_off))
    }

    /// Try the first four starts after the bucket boundary preceding
    /// `in_off`. A start exactly on a boundary thus uses the previous
    /// bucket. Fall back to `map_offset` for everything else, including
    /// interior references, the first string and short tails.
    #[inline(always)]
    pub fn try_start(&self, in_off: u64) -> Option<u64> {
        let bucket = in_off.wrapping_sub(1) >> FRAG_BUCKET_SHIFT;
        let before = self.radix.candidate(bucket as usize, self.starts.len())?;
        let four = self.starts.get(before.checked_add(1)?..)?.first_chunk::<4>()?;
        // Two comparisons select one of four ordered starts.
        let pair = if u64::from(four[2].in_off) <= in_off { 2 } else { 0 };
        let i = pair + usize::from(u64::from(four[pair + 1].in_off) <= in_off);
        let hit = four[i];
        (u64::from(hit.in_off) == in_off).then_some(u64::from(hit.out_off))
    }

    /// The lookup accelerator, indexing these fragments.
    #[inline]
    pub fn radix(&self) -> PreparedOffsetMap<'link> {
        self.radix
    }

    /// The same fragments looked up through `radix`.
    #[inline]
    pub fn with_radix(self, radix: PreparedOffsetMap<'link>) -> Self {
        Self { radix, ..self }
    }
}

#[cfg(test)]
mod tests {
    use super::FragStarts;
    use bald_input_storage::LinkStorage;
    use bald_merge_radix::PreparedOffsetMap;

    #[test]
    fn every_offset_maps_into_the_fragment_that_holds_it() {
        let storage = LinkStorage::new();
        let mut seed = 99u64;
        for case in 1..60usize {
            let fragments: Vec<(u32, u32)> = (0..case * 13)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    let len = match (seed >> 40) % 6 {
                        0 => 1,
                        1 => 64,
                        2 => 200 + (seed >> 20) as u32 % 900,
                        _ => 1 + (seed >> 20) as u32 % 90,
                    };
                    (len, (seed >> 33) as u32 & 0x3fff_ffff)
                })
                .collect();
            for compact in [false, true] {
                let map = FragStarts::build(&storage, compact, fragments.len(), fragments.iter().copied());
                let mut at = 0u64;
                for &(len, out) in &fragments {
                    for inner in [0, u64::from(len) / 2, u64::from(len) - 1] {
                        assert_eq!(map.map_offset(at + inner), Some(u64::from(out) + inner), "case {case}");
                    }
                    at += u64::from(len);
                }
                let &(len, out) = fragments.last().unwrap();
                assert_eq!(map.map_offset(at), Some(u64::from(out) + u64::from(len)));
                for past in [at + 1, at + 64, at + (1 << 20), u64::MAX] {
                    assert_eq!(map.map_offset(past), None);
                }
            }
        }
    }

    #[test]
    fn dense_windows_and_their_tails_map_every_byte() {
        let storage = LinkStorage::new();
        // Include starts on both sides of a bucket boundary, a bucket with
        // many short strings, and a final string reused earlier in the output.
        let lengths = [63, 1, 2, 3, 5, 1, 4, 1, 1, 1, 1, 1, 2, 1, 3, 129, 1, 2, 3, 4];
        for compact in [false, true] {
            for count in 0..=lengths.len() {
                let fragments = lengths[..count].iter().enumerate().map(|(i, &len)| (len, 2048 - 256 * (i as u32 % 8)));
                let map = FragStarts::build(&storage, compact, count, fragments.clone());
                let mut at = 0;
                let mut end = None;
                for (len, out) in fragments {
                    for inner in 0..len {
                        assert_eq!(map.map_offset(at), Some(u64::from(out + inner)), "count {count}, offset {at}");
                        at += 1;
                    }
                    end = Some(u64::from(out + len));
                }
                assert_eq!(map.map_offset(at), end);
                assert_eq!(map.map_offset(at + 1), None);
            }
        }
    }

    #[test]
    fn exact_starts_are_checked_and_long_gaps_keep_their_owner() {
        let storage = LinkStorage::new();
        // Five starts in the first bucket, the fourth on the boundary.
        // Leave gaps on both sides of the fixed-width fill threshold.
        let offsets = [0u32, 7, 9, 22, 64, 65, 66, 67, 68, 69, 576, 1152, 2048, 2050, 2051, 2054, 2055];
        for compact in [false, true] {
            let map = FragStarts::build(
                &storage,
                compact,
                offsets.len(),
                offsets.iter().enumerate().map(|(i, &off)| {
                    let len = offsets.get(i + 1).map_or(5, |&next| next - off);
                    (len, 1000 * (i as u32 % 4))
                }),
            );
            assert_eq!(map.try_start(7), Some(1000));
            assert_eq!(map.try_start(9), Some(2000));
            assert_eq!(map.try_start(22), Some(3000));
            assert_eq!(map.try_start(64), Some(0));
            assert_eq!(map.try_start(68), Some(0));
            assert_eq!(map.try_start(69), None);
            assert_eq!(map.try_start(u64::MAX), None);
            for off in 0..=2061 {
                let owner = offsets.partition_point(|&start| start <= off) - 1;
                let expected = (off <= 2060).then(|| (owner as u64 % 4) * 1000 + u64::from(off - offsets[owner]));
                let hit = map.try_start(u64::from(off));
                if hit.is_some() {
                    assert!(offsets.contains(&off) || off == 2060);
                    assert_eq!(hit, expected);
                }
                assert_eq!(map.map_offset(u64::from(off)), expected);
            }
        }
    }

    #[test]
    fn a_radix_of_another_table_is_refused_rather_than_followed() {
        let storage = LinkStorage::new();
        let map = FragStarts::build(&storage, false, 2, [(4, 100), (4, 50)].into_iter());
        assert_eq!(map.map_offset(5), Some(51));
        for wrong in [&[1u32][..], &[2], &[3], &[u32::MAX], &[]] {
            assert_eq!(map.with_radix(PreparedOffsetMap::wide(wrong)).map_offset(1), None);
        }
    }

    #[test]
    fn direct_buckets_start_at_the_last_fragment_on_or_before_the_boundary() {
        let storage = LinkStorage::new();
        // Many fragments can claim the next bucket. Some fragments span a
        // gap longer than a block. The last one's length never adds slots.
        let offsets = [0u32, 1, 2, 31, 62, 63, 64, 65, 66, 128, 16_383, 16_384, 16_385, 98_304, 98_305];
        for count in 0..=offsets.len() {
            let starts = &offsets[..count];
            let fragments = starts.iter().enumerate().map(|(i, &off)| {
                let len = starts.get(i + 1).map_or(1 << 20, |&next| next - off);
                (len, 1000 - i as u32)
            });
            for compact in [false, true] {
                let map = FragStarts::build(&storage, compact, count, fragments.clone());
                let radix = map.radix();
                let slots = starts.last().map_or(0, |&last| (last / 64 + 1) as usize);
                let width = if compact { size_of::<u16>() } else { size_of::<u32>() };
                assert_eq!(radix.slots().len(), slots * width);
                let mut last_slot = None;
                for bucket in 0..slots {
                    last_slot = starts.partition_point(|&off| off as usize <= bucket * 64).checked_sub(1);
                    assert_eq!(radix.start(bucket), last_slot, "count {count}, bucket {bucket}");
                }
                assert_eq!(radix.start(slots), last_slot);
                assert_eq!(radix.start(usize::MAX), last_slot);
            }
        }
    }

    #[test]
    fn compact_buckets_keep_the_last_index_on_either_side_of_the_u16_limit() {
        let storage = LinkStorage::new();
        for count in [65_535, 65_536, 65_537] {
            let fragments = (0..count).map(|i| (64, i as u32 * 128));
            let map = FragStarts::build(&storage, true, count, fragments);
            let radix = map.radix();
            let bases = radix.block_bases().unwrap();
            assert_eq!(bases.iter().all(|&b| b == 0), count <= 65_536);
            for i in 0..count {
                assert_eq!(radix.start(i), Some(i));
                assert_eq!(radix.candidate(i, count + 1), Some(i));
                if i > 0 && i + 3 <= count {
                    assert_eq!(map.try_start(i as u64 * 64), Some(i as u64 * 128));
                }
                assert_eq!(map.map_offset(i as u64 * 64 + 17), Some(i as u64 * 128 + 17));
            }
            let end = count as u64 * 64;
            assert_eq!(map.map_offset(end), Some(end * 2 - 64));
            assert_eq!(map.map_offset(end + 1), None);
        }
    }

    #[test]
    #[should_panic(expected = "fragment count changed")]
    fn extra_fragments_are_not_published() {
        FragStarts::build(&LinkStorage::new(), false, 1, [(4, 0), (1, 4)].into_iter());
    }

    #[test]
    #[should_panic(expected = "fragment count changed")]
    fn missing_fragments_are_not_published() {
        FragStarts::build(&LinkStorage::new(), true, 3, [(4, 0)].into_iter());
    }
}
