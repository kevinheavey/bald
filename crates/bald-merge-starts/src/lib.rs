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

impl<'link> FragStarts<'link> {
    /// Lay out `count` fragments given in input order, each by its nonzero
    /// length and output offset, from input offset zero.
    pub fn build(
        storage: &'link LinkStorage,
        compact_radix: bool,
        count: usize,
        fragments: impl Iterator<Item = (u32, u32)>,
    ) -> Self {
        let starts = storage.with_arena(|arena| arena.slice_zeroed::<FragStart>(count + 1));
        let mut radix = OrderedRadix::new(compact_radix, count);
        let mut end = FragStart { in_off: 0, out_off: 0 };
        let mut filled = 0;
        for (index, (slot, (len, out_off))) in starts.iter_mut().zip(fragments).enumerate() {
            radix.push(index as u32, end.in_off);
            *slot = FragStart { in_off: end.in_off, out_off };
            end = FragStart { in_off: end.in_off + len, out_off: out_off.wrapping_add(len) };
            filled += 1;
        }
        assert_eq!(filled, count, "fragment count changed");
        starts[count] = end;
        Self { starts, radix: radix.finish(storage) }
    }

    /// The output offset of input offset `in_off`, which may be the end of
    /// the last fragment but no later.
    #[inline(always)]
    pub fn map_offset(&self, in_off: u64) -> Option<u64> {
        let first = self.radix.start((in_off >> FRAG_BUCKET_SHIFT) as usize)?;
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
    fn a_radix_of_another_table_is_refused_rather_than_followed() {
        let storage = LinkStorage::new();
        let map = FragStarts::build(&storage, false, 2, [(4, 100), (4, 50)].into_iter());
        assert_eq!(map.map_offset(5), Some(51));
        for wrong in [&[1u32][..], &[2], &[3], &[u32::MAX], &[]] {
            assert_eq!(map.with_radix(PreparedOffsetMap::wide(wrong)).map_offset(1), None);
        }
    }

    #[test]
    #[should_panic(expected = "fragment count changed")]
    fn missing_fragments_are_not_published() {
        FragStarts::build(&LinkStorage::new(), true, 3, [(4, 0)].into_iter());
    }
}
