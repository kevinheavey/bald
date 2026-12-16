//! Immutable keyed names shared by independent demand scans.
use bald_resolve_extract_types::demand::DemandSlot;
use rustc_hash::FxHashMap;

/// All new slots must also set their filter bit.
/// ```compile_fail,E0616
/// let mut names = bald_resolve_demand_state::catalog::Names::new(1, 1, false);
/// names.slots.insert((1, 2), 0);
/// ```
#[derive(Clone)]
pub struct Names {
    slots: FxHashMap<(u64, usize), usize>,
    bloom: Vec<u64>,
    mask: u64,
    pub track_weak: bool,
}
/// Sixteen bits per candidate, rounded up to a power of two. An oversized
/// hint can safely use one word since the slot table confirms every hit.
fn bloom_bits(total: usize) -> usize {
    total.checked_mul(16).and_then(usize::checked_next_power_of_two).unwrap_or(64).max(64)
}

impl Names {
    #[inline(always)]
    pub fn new(total: usize, largest: usize, track_weak: bool) -> Self {
        let bits = bloom_bits(total);
        let mut names =
            Self { slots: FxHashMap::default(), bloom: vec![0; bits / 64], mask: bits as u64 - 1, track_weak };
        names.slots.reserve(largest);
        names
    }
    #[inline]
    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }
    #[inline]
    pub(super) fn slot(&self, key: &(u64, usize)) -> Option<usize> {
        self.slots.get(key).copied()
    }
    #[inline(always)]
    pub fn may_contain(&self, confirm: u64) -> bool {
        let bit = confirm & self.mask;
        self.bloom.get((bit / 64) as usize).is_some_and(|word| word & (1 << (bit % 64)) != 0)
    }
    #[inline]
    pub fn find(&self, confirm: u64, len: usize) -> Option<DemandSlot> {
        if !self.may_contain(confirm) {
            return None;
        }
        self.slot(&(confirm, len)).map(DemandSlot)
    }
    /// Size the filter for all candidates and reserve slots for the largest
    /// library, retaining the slots already assigned.
    pub fn resize_for(&mut self, total: usize, largest: usize) {
        self.slots.reserve(largest.saturating_sub(self.slots.len()));
        let bits = bloom_bits(total);
        self.bloom = vec![0; bits / 64];
        self.mask = bits as u64 - 1;
        for &(confirm, _) in self.slots.keys() {
            let bit = confirm & self.mask;
            self.bloom[(bit / 64) as usize] |= 1 << (bit % 64);
        }
    }
    pub fn insert(&mut self, confirm: u64, len: usize) -> usize {
        let bit = confirm & self.mask;
        self.bloom[(bit / 64) as usize] |= 1 << (bit % 64);
        let next = self.slots.len();
        *self.slots.entry((confirm, len)).or_insert(next)
    }
}

#[test]
fn resizing_preserves_slots_with_a_power_of_two_filter() {
    let mut names = Names::new(0, 0, false);
    for (i, confirm) in [0, 64, 127, u64::MAX].into_iter().enumerate() {
        assert_eq!(names.insert(confirm, 3), i);
    }
    for (total, bits) in [(4, 64), (5, 128), (129, 4096), (0, 64), (usize::MAX, 64)] {
        names.resize_for(total, 5);
        assert_eq!(names.slot_count(), 4);
        assert_eq!(names.mask, bits - 1);
        assert_eq!(names.mask, Names::new(total, 0, false).mask);
        for (i, confirm) in [0, 64, 127, u64::MAX].into_iter().enumerate() {
            assert_eq!(names.find(confirm, 3).unwrap().0, i);
        }
        assert_eq!(names.insert(64, 3), 1);
    }
}
