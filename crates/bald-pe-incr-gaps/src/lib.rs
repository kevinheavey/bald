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

/// A gap's key: one no section's matches.
pub fn key(rva: u64) -> Vec<u8> {
    [b"\0cold\0".as_slice(), format!("{rva:x}").as_bytes()].concat()
}

/// A cold gap that holds no pinned address. Splitting preserves this proof.
#[repr(transparent)]
struct FreeGap(SectionState);

pub struct Gaps {
    /// By output, each by capacity: a first edit of a Debug object takes
    /// gaps for tens of thousands of sections.
    gaps: rustc_hash::FxHashMap<u32, Vec<FreeGap>>,
    /// What sections left of the gaps they took.
    split: Vec<SectionState>,
}

impl FreeGap {
    #[inline(always)]
    fn eligible(s: &SectionState, pinned: &[Pinned], outputs: &[OutputState]) -> bool {
        if !s.key.starts_with(b"\0cold\0") {
            return false;
        }
        let start = outputs.get(s.out as usize).map_or(0, |o| o.rva + s.off);
        !pinned.iter().any(|pin| (start..start + s.capacity).contains(&pin.rva))
    }
}

impl Gaps {
    /// The gaps of `sections`, but for those holding an old address of
    /// `pinned` definitions in `outputs`: a definition there that moves
    /// leaves a jump in its place.
    pub fn new(sections: &[SectionState], pinned: &[Pinned], outputs: &[OutputState]) -> Self {
        let mut gaps: rustc_hash::FxHashMap<u32, Vec<FreeGap>> = Default::default();
        for gap in sections.iter().filter(|s| FreeGap::eligible(s, pinned, outputs)) {
            gaps.entry(gap.out).or_default().push(FreeGap(gap.clone()));
        }
        gaps.values_mut().for_each(|gaps| gaps.sort_by_key(|s| s.0.capacity));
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
        gaps: &mut Vec<FreeGap>,
        split: &mut Vec<SectionState>,
        (out, rva): (u32, u64),
        align: u64,
        size: u64,
        holds: impl Fn(u64, u64) -> bool,
    ) -> Option<(u64, u64, Vec<u8>)> {
        // No smaller gap holds it.
        let from = gaps.partition_point(|gap| gap.0.capacity < size);
        let at = from
            + gaps[from..].iter().position(|FreeGap(gap)| {
                let base = rva + gap.off;
                let start = base.next_multiple_of(align);
                let capacity = (base + gap.capacity).saturating_sub(start);
                size <= capacity && holds(start, capacity)
            })?;
        let FreeGap(gap) = gaps.remove(at);
        let base = rva + gap.off;
        let (start, end) = (base.next_multiple_of(align), base + gap.capacity);
        let capacity = (size + if size < 256 { 0 } else { size / 4 }).min(end - start);
        if start + capacity < end {
            let len = end - start - capacity;
            let rest =
                SectionState { key: key(start + capacity), out, off: start + capacity - rva, len, capacity: len };
            let at = gaps.partition_point(|gap| gap.0.capacity < rest.capacity);
            gaps.insert(at, FreeGap(rest.clone()));
            split.push(rest);
        }
        Some((start - rva, capacity, gap.key))
    }

    /// The largest gap left in `out`.
    pub fn largest(&self, out: u32) -> Option<u64> {
        self.gaps.get(&out)?.iter().map(|gap| gap.0.capacity).max()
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
        assert_eq!(Gaps::new(&[gap], &[pin(0x2800)], &[output()]).largest(0), Some(0x1000));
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

#[cfg(kani)]
mod proofs;
