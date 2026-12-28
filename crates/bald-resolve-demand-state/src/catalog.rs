//! Immutable keyed names shared by independent demand scans.
use bald_par::{Par, ParIteratorExt};
use bald_resolve_extract_types::demand::DemandSlot;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;

type Slots = FxHashMap<(u64, usize), usize>;
const SHARDS: usize = 16;
fn shard_of(confirm: u64) -> usize {
    (confirm >> 60) as usize
}

/// Each inserted name must also set its filter bit.
/// ```compile_fail,E0616
/// let mut names = bald_resolve_demand_state::catalog::Names::new(1, 1, false);
/// names.slots[0].insert((1, 2), 0);
/// ```
#[derive(Clone)]
pub struct Names {
    /// By the name's hash, so many names can be entered at once.
    slots: [Slots; SHARDS],
    count: usize,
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
            Self { slots: Default::default(), count: 0, bloom: vec![0; bits / 64], mask: bits as u64 - 1, track_weak };
        names.reserve(largest);
        names
    }
    fn reserve(&mut self, names: usize) {
        for slots in &mut self.slots {
            slots.reserve(names.div_ceil(SHARDS).saturating_sub(slots.len()));
        }
    }
    #[inline]
    pub fn slot_count(&self) -> usize {
        self.count
    }
    #[inline]
    pub(super) fn slot(&self, key: &(u64, usize)) -> Option<usize> {
        self.slots[shard_of(key.0)].get(key).copied()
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
        self.reserve(largest);
        let bits = bloom_bits(total);
        self.bloom = vec![0; bits / 64];
        self.mask = bits as u64 - 1;
        for &(confirm, _) in self.slots.iter().flat_map(Slots::keys) {
            let bit = confirm & self.mask;
            self.bloom[(bit / 64) as usize] |= 1 << (bit % 64);
        }
    }
    /// A shared slot for library definitions the inputs cannot request.
    /// No name maps to it, so no reference or definition can update it.
    pub fn inactive_slot(&mut self) -> usize {
        self.count += 1;
        self.count - 1
    }
    pub fn insert(&mut self, confirm: u64, len: usize) -> usize {
        let bit = confirm & self.mask;
        self.bloom[(bit / 64) as usize] |= 1 << (bit % 64);
        let next = self.count;
        let slot = *self.slots[shard_of(confirm)].entry((confirm, len)).or_insert(next);
        self.count += usize::from(slot == next);
        slot
    }
    /// The slot of every (hash, length) in `lists`, entering new names in
    /// parallel when workers are available. Only density is promised for new
    /// slots. Existing numbers and the order within each returned list stay fixed.
    pub fn insert_all(&mut self, par: &Par, lists: &[Vec<(u64, usize)>]) -> Vec<Vec<usize>> {
        // A single worker can return each slot as it inserts it, avoiding
        // the repeated scans of the keys by shard and the final lookup.
        if rayon::current_num_threads() == 1 {
            return lists.iter().map(|list| list.iter().map(|&(h, len)| self.insert(h, len)).collect()).collect();
        }
        let known = self.count;
        let fresh: Vec<usize> = (par.iter_mut(&mut self.slots).enumerate())
            .map(|(shard, slots)| {
                // Provisional slots, dense in this shard above the known ones.
                let mut next = known;
                for &name in lists.iter().flatten().filter(|name| shard_of(name.0) == shard) {
                    slots.entry(name).or_insert_with(|| {
                        next += 1;
                        next - 1
                    });
                }
                next - known
            })
            .collect();
        let bases: Vec<usize> =
            (fresh.iter()).scan(0, |base, &fresh| Some(std::mem::replace(base, *base + fresh))).collect();
        self.count += fresh.iter().sum::<usize>();
        (par.iter_mut(&mut self.slots).zip(&bases)).filter(|&(_, &base)| base != 0).for_each(|(slots, &base)| {
            for slot in slots.values_mut().filter(|slot| **slot >= known) {
                *slot += base;
            }
        });
        for &(confirm, _) in lists.iter().flatten() {
            let bit = confirm & self.mask;
            self.bloom[(bit / 64) as usize] |= 1 << (bit % 64);
        }
        let slots = &self.slots;
        // One library can account for almost all the lookups in a group.
        par.iter(lists)
            .map_par(|par, list| {
                let slot = |name: &(u64, usize)| slots[shard_of(name.0)][name];
                if list.len() < 8192 {
                    list.iter().map(slot).collect()
                } else {
                    par.iter(list).with_min_len(1024).map(slot).collect()
                }
            })
            .collect()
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

#[test]
fn names_entered_together_share_slots_with_earlier_ones() {
    let mut names = Names::new(8, 8, false);
    let name = |i: u64| (i.wrapping_mul(0x9e37_79b9_7f4a_7c15), 3);
    let first: Vec<_> = (0..3).map(|i| names.insert(name(i).0, 3)).collect();
    names.resize_for(300, 200);
    let lists = [(0..200).map(name).collect(), Vec::new(), (100..300).map(name).collect::<Vec<_>>()];
    let slots = bald_test_support_par::par(|par| names.insert_all(par, &lists));
    assert_eq!(slots[0][..3], first);
    assert_eq!(slots[0][100..], slots[2][..100]);
    let mut all: Vec<_> = slots.concat();
    all.sort_unstable();
    all.dedup();
    assert_eq!(all, (0..300).collect::<Vec<_>>());
    assert_eq!(names.slot_count(), 300);
    assert!((0..300).all(|i| names.find(name(i).0, 3).is_some()));
    assert_eq!(names.insert(name(300).0, 3), 300);
}
