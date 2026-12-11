//! What a cold object's sections left between its anchored ones: data no
//! external name pins (a `static` table), and padding. A section a patch
//! lays out with no old slot takes the smallest such gap that holds it
//! before the reserve: a large table rebuilt a little at a time would not
//! fit there. It takes a quarter more than it needs, and the rest stays a
//! gap for the next (a resource directory and its data share one).
use bald_pe_incr_model::SectionState;

/// A gap's key: one no section's matches.
pub fn key(rva: u64) -> Vec<u8> {
    [b"\0cold\0".as_slice(), format!("{rva:x}").as_bytes()].concat()
}

pub struct Gaps {
    /// By capacity.
    gaps: Vec<SectionState>,
    /// What sections left of the gaps they took.
    split: Vec<SectionState>,
}

impl Gaps {
    pub fn new(sections: &[SectionState]) -> Self {
        let mut gaps: Vec<SectionState> = sections.iter().filter(|s| s.key.starts_with(b"\0cold\0")).cloned().collect();
        gaps.sort_unstable_by_key(|s| s.capacity);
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
        let at = self.gaps.iter().position(|gap| {
            let base = rva + gap.off;
            let start = base.next_multiple_of(align);
            let capacity = (base + gap.capacity).saturating_sub(start);
            gap.out == out && size <= capacity && holds(start, capacity)
        })?;
        let gap = self.gaps.remove(at);
        let base = rva + gap.off;
        let (start, end) = (base.next_multiple_of(align), base + gap.capacity);
        let capacity = (size + size / 4).next_multiple_of(16).min(end - start);
        if start + capacity < end {
            let len = end - start - capacity;
            let rest =
                SectionState { key: key(start + capacity), out, off: start + capacity - rva, len, capacity: len };
            let at = self.gaps.partition_point(|gap| gap.capacity < rest.capacity);
            self.gaps.insert(at, rest.clone());
            self.split.push(rest);
        }
        Some((start - rva, capacity, gap.key))
    }

    /// The largest gap left in `out`.
    pub fn largest(&self, out: u32) -> Option<u64> {
        self.gaps.iter().filter(|gap| gap.out == out).map(|gap| gap.capacity).max()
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

    #[test]
    fn sections_share_a_gap() {
        let gap = SectionState { key: key(0x1000), out: 2, off: 0, len: 0x1000, capacity: 0x1000 };
        let mut gaps = Gaps::new(&[gap]);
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
}
