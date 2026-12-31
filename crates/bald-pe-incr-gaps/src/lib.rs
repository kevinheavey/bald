//! What a cold object's sections left between its anchored ones: data no
//! external name pins (a `static` table), and padding. A section a patch
//! lays out with no old slot takes the smallest such gap that holds it
//! before the reserve: a large table rebuilt a little at a time would not
//! fit there. One of 256 bytes or more takes a quarter more than it needs
//! to grow into; a smaller one (unwind records, a few bytes each and tens of
//! thousands in a Debug object) takes only its size, as the gaps are its
//! object's old footprint, which an edit that moves everything fills again.
//! The rest stays a gap for the next (a resource directory and its data
//! share one), which aligns its own start.
pub mod reuse;

use bald_pe_incr_model::{OutputState, Pinned, SectionState};
use std::collections::{BTreeMap, VecDeque};

// Equal capacities retain input order. Split remainders precede existing
// gaps of the same capacity, just as in the original best-fit search.
enum ByCapacity {
    Small(Vec<FreeGap>),
    Large(BTreeMap<u64, VecDeque<FreeGap>>),
}

impl ByCapacity {
    // At most one remainder replaces a gap. A short list stays short
    // throughout allocation, so it never needs per-capacity queues.
    fn append(&mut self, gap: FreeGap) {
        match self {
            Self::Small(rows) => {
                rows.push(gap);
                if rows.len() > 64 {
                    let mut buckets = BTreeMap::<_, VecDeque<_>>::new();
                    for row in rows.drain(..) {
                        buckets.entry(row.0.capacity).or_default().push_back(row);
                    }
                    *self = Self::Large(buckets);
                }
            }
            Self::Large(buckets) => buckets.entry(gap.0.capacity).or_default().push_back(gap),
        }
    }
}

// Both storage modes use the same allocation arithmetic. Keep the
// short-list operations directly callable without constructing a tree.
trait GapQueue {
    fn take(&mut self, size: u64, fits: impl Fn(&FreeGap) -> bool) -> Option<FreeGap>;
    fn put_back(&mut self, rest: FreeGap);
}

// Keep the remainder in its original stack slot in both callers.
macro_rules! put_back_small {
    ($rows:ident, $rest:ident) => {{
        let at = $rows.partition_point(|g| g.0.capacity < $rest.0.capacity);
        // The proof's model of `insert` needs a place before the end.
        if at == $rows.len() {
            $rows.push($rest);
        } else {
            $rows.insert(at, $rest);
        }
    }};
}

impl GapQueue for Vec<FreeGap> {
    #[inline(always)]
    fn take(&mut self, size: u64, fits: impl Fn(&FreeGap) -> bool) -> Option<FreeGap> {
        let from = self.partition_point(|g| g.0.capacity < size);
        let at = from + self[from..].iter().position(fits)?;
        Some(self.remove(at))
    }

    #[inline(always)]
    fn put_back(&mut self, rest: FreeGap) {
        put_back_small!(self, rest);
    }
}

impl GapQueue for ByCapacity {
    fn take(&mut self, size: u64, fits: impl Fn(&FreeGap) -> bool) -> Option<FreeGap> {
        match self {
            Self::Small(rows) => rows.take(size, fits),
            Self::Large(buckets) => {
                let (len, gap, empty) = buckets.range_mut(size..).find_map(|(&len, bucket)| {
                    let at = bucket.iter().position(&fits)?;
                    Some((len, bucket.remove(at)?, bucket.is_empty()))
                })?;
                if empty {
                    buckets.remove(&len);
                }
                Some(gap)
            }
        }
    }

    fn put_back(&mut self, rest: FreeGap) {
        match self {
            Self::Small(rows) => put_back_small!(rows, rest),
            Self::Large(buckets) => buckets.entry(rest.0.capacity).or_default().push_front(rest),
        }
    }
}

/// A gap's key: one no section's matches.
pub fn key(rva: u64) -> Vec<u8> {
    [b"\0cold\0".as_slice(), format!("{rva:x}").as_bytes()].concat()
}

/// Take the `len` bytes at each address of `jumps` out of the gaps among
/// `sections`: a name that moved to another object leaves a jump there, which
/// a section that took the gap would lose its start to. They are freed, as
/// no section has their key.
pub fn reserve(sections: &mut Vec<SectionState>, jumps: &[u64], len: u64, outputs: &[OutputState]) {
    // The gaps with room by address: an object can have thousands of them, and give up as many names.
    let place = |s: &SectionState| {
        let start = outputs.get(s.out as usize).map_or(0, |o| o.rva + s.off);
        (s.key.starts_with(b"\0cold\0") && s.capacity != 0).then_some(start)
    };
    let mut gaps: std::collections::BTreeMap<u64, usize> =
        sections.iter().enumerate().filter_map(|(at, s)| Some((place(s)?, at))).collect();
    for &jump in jumps {
        let before = gaps.range(..=jump).next_back().map(|(&start, &at)| (start, at));
        let Some((start, at)) = before.filter(|&(start, at)| jump - start < sections[at].capacity) else { continue };
        gaps.remove(&start);
        let gap = sections.swap_remove(at);
        if let Some(start) = sections.get(at).and_then(place) {
            gaps.insert(start, at);
        }
        let (base, end) = (outputs[gap.out as usize].rva, outputs[gap.out as usize].rva + gap.off + gap.capacity);
        let after = (jump + len).min(end);
        let mut part = |key: Vec<u8>, from: u64, to: u64| {
            if from < to {
                let section = SectionState { key, out: gap.out, off: from - base, len: to - from, capacity: to - from };
                if let Some(start) = place(&section) {
                    gaps.insert(start, sections.len());
                }
                sections.push(section);
            }
        };
        part(key(base + gap.off), base + gap.off, jump);
        part([b"\0jump\0".as_slice(), format!("{jump:x}").as_bytes()].concat(), jump, after);
        part(key(after), after, end);
    }
}

/// A cold gap that holds no pinned address. Splitting preserves this proof.
#[repr(transparent)]
struct FreeGap(SectionState);

pub struct Gaps {
    /// By output, each by capacity: a first edit of a Debug object takes
    /// gaps for tens of thousands of sections.
    gaps: rustc_hash::FxHashMap<u32, ByCapacity>,
    /// What sections left of the gaps they took.
    split: Vec<SectionState>,
}

impl FreeGap {
    #[inline(always)]
    fn eligible(s: &SectionState, pinned: &[Pinned], sorted: Option<&[u64]>, outputs: &[OutputState]) -> bool {
        let start = outputs.get(s.out as usize).map_or(0, |o| o.rva + s.off);
        let Some(pins) = sorted else {
            return !pinned.iter().any(|pin| (start..start + s.capacity).contains(&pin.rva));
        };
        let at = pins.partition_point(|&pin| pin < start);
        pins.get(at).is_none_or(|&pin| pin - start >= s.capacity)
    }
}

impl Gaps {
    /// The gaps of `sections`, but for those holding an old address of
    /// `pinned` definitions in `outputs`: a definition there that moves
    /// leaves a jump in its place.
    pub fn new(sections: &[SectionState], pinned: &[Pinned], outputs: &[OutputState]) -> Self {
        let mut gaps: rustc_hash::FxHashMap<u32, ByCapacity> = Default::default();
        let mut cold = sections.iter().filter(|s| s.key.starts_with(b"\0cold\0")).peekable();
        // One large pin list may protect only a handful of gaps. Check
        // actual gap count before paying for a sorted copy of the pins.
        let index_pins =
            pinned.len() > 8 && sections.len() >= 32 && cold.peek().is_some() && cold.clone().nth(31).is_some();
        let sorted = index_pins.then(|| {
            let mut pins: Vec<_> = pinned.iter().map(|pin| pin.rva).collect();
            pins.sort_unstable();
            pins
        });
        for gap in cold.filter(|s| FreeGap::eligible(s, pinned, sorted.as_deref(), outputs)) {
            let by_size = gaps.entry(gap.out).or_insert_with(|| ByCapacity::Small(Vec::new()));
            by_size.append(FreeGap(gap.clone()));
        }
        for by_size in gaps.values_mut() {
            if let ByCapacity::Small(rows) = by_size {
                rows.sort_by_key(|row| row.0.capacity);
            }
        }
        Gaps { gaps, split: Vec::new() }
    }

    /// The smallest gap in output `out` (at `rva`) that holds `size` bytes
    /// aligned to `align` and lets `holds` the place it would get: the
    /// section's offset and capacity, and the key of the gap it used.
    pub fn take(
        &mut self,
        (out, rva): (u32, u64),
        align: u64,
        size: u64,
        holds: impl Fn(u64, u64) -> bool,
    ) -> Option<(u64, u64, Vec<u8>)> {
        let gaps = self.gaps.get_mut(&out)?;
        Self::take_from(gaps, &mut self.split, (out, rva), align, size, holds)
    }

    // Work on one output's capacity-sorted list. The caller has already
    // excluded pinned gaps and empty contributions.
    #[inline(always)]
    fn take_from(
        gaps: &mut impl GapQueue,
        split: &mut Vec<SectionState>,
        (out, rva): (u32, u64),
        align: u64,
        size: u64,
        holds: impl Fn(u64, u64) -> bool,
    ) -> Option<(u64, u64, Vec<u8>)> {
        // No smaller gap holds it.
        let FreeGap(gap) = gaps.take(size, |FreeGap(gap)| {
            let base = rva + gap.off;
            let start = base.next_multiple_of(align);
            let capacity = (base + gap.capacity).saturating_sub(start);
            size <= capacity && holds(start, capacity)
        })?;
        let base = rva + gap.off;
        let (start, end) = (base.next_multiple_of(align), base + gap.capacity);
        let capacity = (size + if size < 256 { 0 } else { size / 4 }).min(end - start);
        if start + capacity < end {
            let len = end - start - capacity;
            let rest =
                SectionState { key: key(start + capacity), out, off: start + capacity - rva, len, capacity: len };
            gaps.put_back(FreeGap(rest.clone()));
            split.push(rest);
        }
        Some((start - rva, capacity, gap.key))
    }

    /// The largest gap left in `out`.
    pub fn largest(&self, out: u32) -> Option<u64> {
        match self.gaps.get(&out)? {
            ByCapacity::Small(rows) => rows.last().map(|row| row.0.capacity),
            ByCapacity::Large(buckets) => buckets.last_key_value().map(|(&len, _)| len),
        }
    }

    /// What no section took of a split gap, which stays the object's: those
    /// `used` does not name.
    pub fn rest(self, used: impl Fn(&[u8]) -> bool) -> impl Iterator<Item = SectionState> {
        self.split.into_iter().filter(move |rest| !used(&rest.key))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A gap that holds a pinned definition's old address keeps it free for
    /// the jump a moved definition leaves there.
    #[test]
    fn gaps_holding_a_pin_stay_free() {
        let gap = SectionState { key: key(0x1000), out: 0, off: 0, len: 0x1000, capacity: 0x1000 };
        let output = || OutputState {
            name: b".text".to_vec(),
            chars: 0,
            rva: 0x1000,
            file_off: 0,
            size: 0x2000,
            raw: 0x2000,
            reserve: (0x2000, 0x2000),
            cursor: 0x2000,
        };
        let pin = |rva| Pinned { key: 1, rva, thunk_room: 16 };
        assert_eq!(Gaps::new(std::slice::from_ref(&gap), &[pin(0x1800)], &[output()]).largest(0), None);
        assert_eq!(Gaps::new(std::slice::from_ref(&gap), &[pin(0x3000), pin(0x1000)], &[output()]).largest(0), None);
        assert_eq!(Gaps::new(&[gap], &[pin(0x2000), pin(0xfff)], &[output()]).largest(0), Some(0x1000));
    }

    /// A section placed in a gap keeps clear of the jumps in it.
    #[test]
    fn reserved_jumps_split_a_gap() {
        let output = OutputState {
            name: b".text".to_vec(),
            chars: 0,
            rva: 0x1000,
            file_off: 0,
            size: 0x2000,
            raw: 0x2000,
            reserve: (0x2000, 0x2000),
            cursor: 0x2000,
        };
        let mut sections = vec![SectionState { key: key(0x1000), out: 0, off: 0, len: 0x100, capacity: 0x100 }];
        reserve(&mut sections, &[0x1000, 0x1080, 0x1000, 0x10fe, 0x1100], 5, std::slice::from_ref(&output));
        let mut parts: Vec<_> = sections.iter().map(|s| (s.off, s.capacity, s.key.starts_with(b"\0jump\0"))).collect();
        parts.sort_unstable();
        assert_eq!(parts, [(0, 5, true), (5, 0x7b, false), (0x80, 5, true), (0x85, 0x79, false), (0xfe, 2, true)]);
        let mut gaps = Gaps::new(&sections, &[], &[output]);
        assert_eq!(gaps.take((0, 0x1000), 16, 16, |_, _| true).unwrap().0, 0x90);
        assert_eq!(gaps.take((0, 0x1000), 16, 0x70, |_, _| true).unwrap().0, 0x10);
    }

    #[test]
    fn equal_sizes_preserve_order_and_prefer_a_new_remainder() {
        let gap = |off, len| SectionState { key: key(off), out: 0, off, len, capacity: len };
        let mut gaps = Gaps::new(&[gap(80, 8), gap(32, 8), gap(0, 16), gap(64, 8)], &[], &[]);
        let take = |gaps: &mut Gaps, min| gaps.take((0, 0), 8, 8, |at, _| at >= min).unwrap().0;
        assert_eq!(take(&mut gaps, 0), 80);
        assert_eq!(take(&mut gaps, 64), 64);
        assert_eq!(gaps.take((0, 0), 8, 8, |at, _| at == 0).unwrap().0, 0);
        assert_eq!(take(&mut gaps, 0), 8);
        assert_eq!(take(&mut gaps, 0), 32);
        assert_eq!(gaps.largest(0), None);
    }

    #[test]
    fn indexed_and_linear_gaps_agree_on_pins_ties_and_splits() {
        for count in [8, 31, 32, 64, 65, 130] {
            let sections: Vec<_> = (0..count)
                .map(|i| SectionState { key: key(i * 16), out: 0, off: i * 16, len: 16, capacity: 16 })
                .collect();
            let output = OutputState {
                name: vec![],
                chars: 0,
                rva: 0,
                file_off: 0,
                size: count * 16,
                raw: count * 16,
                reserve: (0, 0),
                cursor: 0,
            };
            let pins: Vec<_> = (0..12)
                .rev()
                .map(|i| Pinned { key: 1, rva: if i == 0 { 16 } else { count * 16 + i }, thunk_room: 0 })
                .collect();
            let mut gaps = Gaps::new(&sections, &pins, &[output]);
            for i in (0..count).filter(|&i| i != 1) {
                for off in [i * 16, i * 16 + 8] {
                    assert_eq!(gaps.take((0, 0), 8, 8, |_, _| true).unwrap().0, off);
                }
            }
            assert_eq!(gaps.largest(0), None);
        }
    }

    #[test]
    fn sections_share_a_gap() {
        let gap = SectionState { key: key(0x1000), out: 2, off: 0, len: 0x1000, capacity: 0x1000 };
        let mut gaps = Gaps::new(&[gap], &[], &[]);
        let (off, capacity, used) = gaps.take((2, 0x1000), 16, 0x100, |_, _| true).unwrap();
        assert_eq!((off, capacity, used), (0, 0x140, key(0x1000)));
        let (off, capacity, used) = gaps.take((2, 0x1000), 16, 0x800, |_, _| true).unwrap();
        assert_eq!((off, capacity, used), (0x140, 0xa00, key(0x1140)));
        assert!(gaps.take((2, 0x1000), 16, 0x800, |_, _| true).is_none());
        assert_eq!(gaps.largest(2), Some(0x1000 - 0x140 - 0xa00));
        let rest: Vec<_> = gaps.rest(|key| key == super::key(0x1140).as_slice()).collect();
        assert_eq!(rest.len(), 1);
        assert_eq!((rest[0].off, rest[0].capacity), (0xb40, 0x4c0));
    }

    /// Small records (unwind data) take their size, each aligned as it
    /// needs: a gap their old copies left holds them again.
    #[test]
    fn small_records_refill_their_gap() {
        let gap = SectionState { key: key(0x1000), out: 1, off: 0, len: 0x40, capacity: 0x40 };
        let mut gaps = Gaps::new(&[gap], &[], &[]);
        let mut taken = Vec::new();
        while let Some((off, capacity, _)) = gaps.take((1, 0x1000), 4, 9, |_, _| true) {
            taken.push((off, capacity));
        }
        assert_eq!(taken, [(0, 9), (12, 9), (24, 9), (36, 9), (48, 9)]);
    }
}
