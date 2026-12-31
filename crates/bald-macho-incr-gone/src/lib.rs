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

/// The old atoms of a key, by object and index.
#[derive(Default)]
struct Same {
    atoms: Vec<(usize, usize)>,
    /// How many are taken before the first free one.
    taken: usize,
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
    by_key: rustc_hash::FxHashMap<(u32, u64), Same>,
    by_slot: FxHashMap<u32, FreeSlots>,
}

/// Slots by size, smallest first. A claim leaves the rest where they are, as
/// an edit can take tens of thousands, mostly from the front.
#[derive(Default)]
pub struct FreeSlots {
    /// Each slot's size, and its atom's object and index.
    slots: Vec<(u64, usize, usize)>,
    /// From each slot, a later one with only taken ones between, or itself.
    next: Vec<usize>,
    /// By a claim's size and alignment, where the last such one ended: none
    /// before fits, as no slot becomes free again.
    after: FxHashMap<(u64, u64, u64), usize>,
}

impl FreeSlots {
    fn new(mut slots: Vec<(u64, usize, usize)>) -> Self {
        slots.sort_unstable();
        Self { slots, ..Self::default() }
    }

    /// The first slot not taken from `at` on, or their count.
    fn free(&mut self, mut at: usize, taken: &[Vec<bool>]) -> usize {
        while let Some(&(_, object, index)) = self.slots.get(at) {
            if self.next[at] == at {
                if !taken[object][index] {
                    break;
                }
                self.next[at] = at + 1;
            }
            // Halve the way for later searches.
            self.next[at] = self.next[self.next[at]];
            at = self.next[at];
        }
        at
    }

    /// The smallest free slot that holds `size` bytes at an address that is
    /// `offset` past a multiple of `mask + 1`, marked `taken`.
    fn claim(
        &mut self,
        (size, mask, offset): (u64, u64, u64),
        old: &[Vec<AtomState>],
        taken: &mut [Vec<bool>],
    ) -> Option<(usize, usize)> {
        if self.next.is_empty() {
            self.next = (0..=self.slots.len()).collect();
        }
        let slots = &self.slots;
        let mut at =
            *(self.after.entry((size, mask, offset))).or_insert_with(|| slots.partition_point(|slot| slot.0 < size));
        let found = loop {
            at = self.free(at, taken);
            let Some(&(_, object, index)) = self.slots.get(at) else { break None };
            if old[object][index].addr & mask == offset {
                taken[object][index] = true;
                break Some((object, index));
            }
            at += 1;
        };
        self.after.insert((size, mask, offset), at);
        found
    }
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
        let mut by_key: rustc_hash::FxHashMap<_, Same> = rustc_hash::FxHashMap::default();
        let mut by_slot: FxHashMap<u32, Vec<(u64, usize, usize)>> = FxHashMap::default();
        for (object, atoms) in old.iter().enumerate().skip(first) {
            for (index, atom) in atoms.iter().enumerate() {
                let Some(key) = reusable_key(atom) else { continue };
                by_key.entry(key).or_default().atoms.push((object, index));
                by_slot.entry(atom.out_sec).or_default().push((atom.slot, object, index));
            }
        }
        let by_slot = by_slot.into_iter().map(|(out, slots)| (out, FreeSlots::new(slots))).collect();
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
        let same = self.by_key.get_mut(&(out, key))?;
        same.taken += same.atoms[same.taken..].iter().take_while(|&&(object, index)| self.taken[object][index]).count();
        Self::claim_same(&same.atoms[same.taken..], size, self.old, &mut self.taken, fits)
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

    /// The smallest free old slot in section `out`, of the `own` object's
    /// (by section) or else of a removed one's, that holds `size` bytes at an
    /// address `offset` past a multiple of `mask + 1`, marked `taken`.
    pub fn smallest(
        &mut self,
        own: &mut FxHashMap<u32, FreeSlots>,
        out: u32,
        room: (u64, u64, u64),
    ) -> Option<(usize, usize)> {
        [own, &mut self.by_slot]
            .into_iter()
            .find_map(|slots| slots.get_mut(&out)?.claim(room, self.old, &mut self.taken))
    }

    /// The slots of an object not taken yet, by section, but for those of
    /// atoms a name others reach or a shared literal pinned.
    pub fn own_slots(&self, object: usize) -> FxHashMap<u32, FreeSlots> {
        let mut free: FxHashMap<u32, Vec<(u64, usize, usize)>> = FxHashMap::default();
        for (index, atom) in self.old[object].iter().enumerate() {
            if !self.taken[object][index] && !atom.pinned {
                free.entry(atom.out_sec).or_default().push((atom.slot, object, index));
            }
        }
        free.into_iter().map(|(out, slots)| (out, FreeSlots::new(slots))).collect()
    }
}

/// Finds the recorded atom of an object at an address.
pub struct AtomsAt<'a, 's> {
    state: &'a StateView<'s>,
    objects: FxHashMap<usize, (usize, Vec<AtomRange>)>,
}

/// An atom's start, the end of its slot, and its output section.
type AtomRange = (u64, u64, u32);

impl<'a, 's> AtomsAt<'a, 's> {
    /// So many searches of an object read its atoms in turn.
    const FEW: usize = 8;

    pub fn new(state: &'a StateView<'s>) -> Self {
        Self { state, objects: FxHashMap::default() }
    }

    /// The first atom of `object` whose slot holds `addr`.
    pub fn find(&mut self, object: usize, addr: u64) -> Option<AtomRange> {
        let state = self.state;
        let ranges = || state.atoms(object).map(|atom| (atom.addr, atom.addr.wrapping_add(atom.slot), atom.out_sec));
        let holds = |&(start, end, _): &AtomRange| start <= addr && addr < end;
        let (searches, sorted) = self.objects.entry(object).or_default();
        *searches += 1;
        if *searches == Self::FEW {
            sorted.extend(ranges().filter(|&(start, end, _)| start < end));
            sorted.sort_unstable();
            sorted.dedup();
            // Of slots that overlap the first in the record counts.
            if sorted.windows(2).any(|pair| pair[0].1 > pair[1].0) {
                sorted.clear();
            }
        }
        if sorted.is_empty() {
            return ranges().find(holds);
        }
        let after = sorted.partition_point(|&(start, ..)| start <= addr);
        sorted[..after].last().copied().filter(holds)
    }
}
