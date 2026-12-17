//! Free slots of the atoms of objects a Mach-O patch removes.
use bald_macho_incr_state::{AtomState, StateView};
use rustc_hash::FxHashMap;

/// How many of the given recorded objects refer to each global: all their
/// references, or with `live` only those from atoms the old link kept.
#[must_use]
pub fn ref_counts<'a>(
    state: &StateView<'_>,
    objects: impl Iterator<Item = &'a usize>,
    live: bool,
) -> FxHashMap<usize, u32> {
    let mut counts: FxHashMap<usize, u32> = FxHashMap::default();
    for &index in objects {
        let refs: Box<dyn Iterator<Item = usize>> =
            if live { Box::new(state.live_refs(index)) } else { Box::new(state.refs(index)) };
        for global in refs {
            *counts.entry(global).or_default() += 1;
        }
    }
    counts
}

/// The old atoms of objects a patch removes (rustc codegen units that are
/// gone) that no new atom has taken back: their slots are free for the
/// added units' atoms, which are mostly the same items under another unit's
/// name. An edit that moves items between units then reuses their room in
/// place of the section's reserve, which each such edit used to drain by
/// the size of everything that moved (a 29 KiB constant of ripgrep's
/// moved back and forth on each of its dev edit loop's add-function and
/// revert steps, and every third such pair linked in full).
pub struct Gone<'a> {
    old: &'a [Vec<AtomState>],
    taken: Vec<Vec<bool>>,
    /// By section and key: the same item, or one of the same contents.
    by_key: rustc_hash::FxHashMap<(u32, u64), Vec<(usize, usize)>>,
    /// By section, smallest slot first.
    by_slot: rustc_hash::FxHashMap<u32, Vec<(u64, usize, usize)>>,
}

#[inline(always)]
fn reusable_key(atom: &AtomState) -> Option<(u32, u64)> {
    (!atom.pinned && !atom.shared).then_some((atom.out_sec, atom.key))
}

impl<'a> Gone<'a> {
    /// `old` holds every replaced object's old atoms, the removed ones'
    /// from `first`. A pinned atom (one defining a name others reach) and
    /// one another object's copy was folded into are never offered.
    pub fn new(old: &'a [Vec<AtomState>], first: usize) -> Self {
        let mut by_key: rustc_hash::FxHashMap<(u32, u64), Vec<(usize, usize)>> = rustc_hash::FxHashMap::default();
        let mut by_slot: rustc_hash::FxHashMap<u32, Vec<(u64, usize, usize)>> = rustc_hash::FxHashMap::default();
        for (object, atoms) in old.iter().enumerate().skip(first) {
            for (index, atom) in atoms.iter().enumerate() {
                let Some(key) = reusable_key(atom) else { continue };
                by_key.entry(key).or_default().push((object, index));
                by_slot.entry(atom.out_sec).or_default().push((atom.slot, object, index));
            }
        }
        by_slot.values_mut().for_each(|slots| slots.sort_unstable());
        let taken = old.iter().map(|atoms| vec![false; atoms.len()]).collect();
        Self { old, taken, by_key, by_slot }
    }
    /// Anchor and same-object placement share these claims with moved atoms.
    #[inline]
    pub fn taken(&self) -> &[Vec<bool>] {
        &self.taken
    }
    #[inline]
    pub fn atoms(&self) -> &'a [Vec<AtomState>] {
        self.old
    }
    #[inline]
    pub fn mark_taken(&mut self, object: usize, index: usize) {
        self.taken[object][index] = true;
    }

    /// A free old atom with this `key` in section `out` whose slot holds
    /// `size` bytes at an address `fits`, marked `taken`.
    pub fn same(&mut self, (out, key, size): (u32, u64, u64), fits: impl Fn(u64) -> bool) -> Option<(usize, usize)> {
        Self::claim_same(self.by_key.get(&(out, key))?, size, self.old, &mut self.taken, fits)
    }

    #[inline(always)]
    fn claim_same(
        candidates: &[(usize, usize)],
        size: u64,
        old: &[Vec<AtomState>],
        taken: &mut [Vec<bool>],
        fits: impl Fn(u64) -> bool,
    ) -> Option<(usize, usize)> {
        let found = candidates.iter().copied().find(|&(object, index)| {
            !taken[object][index] && old[object][index].slot >= size && fits(old[object][index].addr)
        })?;
        taken[found.0][found.1] = true;
        Some(found)
    }

    /// The smallest free old slot in section `out` that holds `size` bytes
    /// at an address `fits`, marked `taken`.
    pub fn smallest(&mut self, (out, size): (u32, u64), fits: impl Fn(u64) -> bool) -> Option<(usize, usize)> {
        Self::claim_smallest(self.by_slot.get_mut(&out)?, size, self.old, &mut self.taken, fits)
    }

    #[inline(always)]
    fn claim_smallest(
        slots: &mut Vec<(u64, usize, usize)>,
        size: u64,
        old: &[Vec<AtomState>],
        taken: &mut [Vec<bool>],
        fits: impl Fn(u64) -> bool,
    ) -> Option<(usize, usize)> {
        // (Slots taken since are dropped as they are met.)
        slots.retain(|&(_, object, index)| !taken[object][index]);
        let first = slots.partition_point(|&(slot, _, _)| slot < size);
        let at = (first..slots.len()).find(|&at| fits(old[slots[at].1][slots[at].2].addr))?;
        let (_, object, index) = slots.remove(at);
        taken[object][index] = true;
        Some((object, index))
    }
}
