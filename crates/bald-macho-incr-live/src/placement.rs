use bald_incremental_slots::IncrementalSlack;
use bald_macho_core::OutSec;
use bald_macho_incr_state::AtomState;
use bald_macho_input::{MachoObject, MachoSection};

/// The room a placed atom may fill, using the full link's slack.
pub fn slot(atom: &MachoSection, slack: IncrementalSlack) -> u64 {
    bald_macho_core::incremental_atom_slot(&atom.segname, &atom.sectname, atom.flags, atom.size, slack)
}

/// What a patch gives the atoms it places in a laid-out section of `size`:
/// frames slack while compact unwind can still name them, and code the
/// roomiest slots, which the section's reserve bounds.
pub fn patch_slack(size: u64) -> IncrementalSlack {
    IncrementalSlack { frames: bald_macho_core::eh_frame_slack(size), code: bald_incremental_slots::CodeLevel::Ladder }
}

pub fn defines_external(object: &MachoObject, symbols: &[usize]) -> bool {
    symbols.iter().any(|&index| object.symbols[index].is_ext())
}

/// A section's final owned code slot may consume its unused reserve without
/// changing the function's public address. Reserve it before any append so
/// another changed atom cannot take the same bytes. Occupied neighbours are
/// never moved to make room; in particular no unrelocated address is rewritten.
pub fn extend_tails(
    objects: &[MachoObject<'_>],
    keys: &[Vec<u64>],
    live: &[Vec<bool>],
    sections: &[OutSec],
    state: &bald_macho_incr_state::StateView<'_>,
    old: &mut [Vec<AtomState>],
    cursors: &mut [u64],
) {
    for (oi, object) in objects.iter().enumerate() {
        // Each old atom's index by key, `None` where keys repeat: the
        // scan per new atom was quadratic in a codegen unit's functions.
        let mut by_key: rustc_hash::FxHashMap<u64, Option<std::num::NonZeroUsize>> = rustc_hash::FxHashMap::default();
        for (index, before) in old[oi].iter().enumerate() {
            by_key.entry(before.key).and_modify(|seen| *seen = None).or_insert(std::num::NonZeroUsize::new(index + 1));
        }
        for (ai, atom) in object.sections.iter().enumerate() {
            if !live[oi][ai]
                || atom.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS == 0
                    && !bald_macho_core::section_policy(&atom.segname, &atom.sectname, atom.flags).exact()
            {
                continue;
            }
            let Some(&Some(index)) = by_key.get(&keys[oi][ai]) else {
                continue;
            };
            let before = &mut old[oi][index.get() - 1];
            let out = before.out_sec as usize;
            let Some(section) = sections.get(out) else {
                continue;
            };
            if before.shared
                || before.slot >= atom.size
                || section.segname != atom.segname
                || section.sectname != atom.sectname
                || atom.alignment_padding(before.addr) != 0
                || before.addr.checked_add(before.slot) != section.addr.checked_add(cursors[out])
            {
                continue;
            }
            let need = slot(atom, patch_slack(section.extent.allocated()));
            let Some(end) = before
                .addr
                .checked_add(need)
                .and_then(|v| v.checked_sub(section.addr))
                .filter(|&end| end <= section.extent.allocated())
            else {
                continue;
            };
            // Even a zero-sized atom at the old cursor owns that address.
            // An unchanged alias there must not become an interior label.
            let boundary = before.addr + before.slot;
            if (0..state.object_count())
                .any(|index| state.atoms(index).any(|other| other.out_sec == before.out_sec && other.addr >= boundary))
            {
                continue;
            }
            cursors[out] = end;
            before.slot = need;
        }
    }
}

/// Preserve merged attributes, checking retained state only when contributions change.
pub fn attributes_preserved(
    objects: &[MachoObject<'_>],
    live: &[Vec<bool>],
    old: &[Vec<AtomState>],
    sections: &[OutSec],
    state: &bald_macho_incr_state::StateView<'_>,
    replaced: &[usize],
) -> bool {
    use rustc_hash::{FxHashMap, FxHashSet};
    const INSTRUCTIONS: u32 = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;
    // These linker-only input hints are consumed by the current liveness pass.
    // They do not affect the loader or the retained output's layout policy.
    const LIVENESS: u32 = bald_macho_types::S_ATTR_NO_DEAD_STRIP | bald_macho_types::S_ATTR_LIVE_SUPPORT;
    const OTHER: u32 = !(INSTRUCTIONS | LIVENESS | bald_macho_types::SECTION_TYPE);
    fn summarize(items: impl Iterator<Item = (usize, u32)>) -> FxHashMap<usize, u32> {
        let mut flags: FxHashMap<usize, u32> = FxHashMap::default();
        for (out, attrs) in items {
            *flags.entry(out).or_insert(attrs) |= attrs & INSTRUCTIONS;
        }
        flags
    }
    let output = |atom: &bald_macho_input::MachoSection| {
        sections.iter().position(|section| section.segname == atom.segname && section.sectname == atom.sectname)
    };
    let mut affected = FxHashSet::default();
    for oi in 0..old.len().max(objects.len()) {
        let before = summarize(
            old.get(oi).into_iter().flatten().map(|atom| (atom.out_sec as usize, atom.section_attrs & !LIVENESS)),
        );
        let after = summarize(objects.get(oi).zip(live.get(oi)).into_iter().flat_map(|(object, live)| {
            object.sections.iter().enumerate().filter_map(|(ai, atom)| {
                if !live[ai] || crate::match_atoms::skipped(atom) {
                    return None;
                }
                Some((output(atom)?, atom.flags & !(bald_macho_types::SECTION_TYPE | LIVENESS)))
            })
        }));
        for &out in before.keys().chain(after.keys()) {
            if before.get(&out).copied().unwrap_or(0) != after.get(&out).copied().unwrap_or(0) {
                affected.insert(out);
            }
        }
    }
    if affected.is_empty() {
        return true;
    }
    // Adding/removing code can leave the output attributes unchanged because
    // other inputs still contribute them. No unchanged object is reparsed.
    let mut now: FxHashMap<usize, u32> = affected.iter().map(|&out| (out, 0)).collect();
    for (oi, object) in objects.iter().enumerate() {
        for (ai, atom) in object.sections.iter().enumerate() {
            if !live[oi][ai] || crate::match_atoms::skipped(atom) {
                continue;
            }
            let Some(out) = output(atom).filter(|out| affected.contains(out)) else {
                continue;
            };
            if atom.flags & OTHER != sections[out].flags & OTHER {
                return false;
            }
            *now.get_mut(&out).unwrap() |= atom.flags & INSTRUCTIONS;
        }
    }
    let replaced: FxHashSet<_> = replaced.iter().copied().collect();
    for oi in 0..state.object_count() {
        if replaced.contains(&oi) {
            continue;
        }
        for atom in state.atoms(oi) {
            let out = atom.out_sec as usize;
            if let Some(flags) = now.get_mut(&out) {
                if atom.section_attrs & OTHER != sections[out].flags & OTHER {
                    return false;
                }
                *flags |= atom.section_attrs & INSTRUCTIONS;
            }
        }
    }
    now.into_iter().all(|(out, flags)| flags == sections[out].flags & INSTRUCTIONS)
}

/// A stronger section alignment can keep its base only if it already satisfies it.
#[inline]
pub fn raise_alignment(atom: &MachoSection, out: &mut OutSec) -> Result<bool, &'static str> {
    if atom.align_pow2 <= out.align_pow2 {
        return Ok(false);
    }
    let align = 1u64 << atom.align_pow2;
    if !out.addr.is_multiple_of(align) || (!out.zerofill && !u64::from(out.offset).is_multiple_of(align)) {
        return Err("an increased section alignment requires moving its base");
    }
    out.align_pow2 = atom.align_pow2;
    Ok(true)
}

/// Whether a changed object's old atom that no new atom took back lies in a
/// section that keeps no room. Some of those (initializer and terminator
/// pointers, interposing tuples, Objective-C lists) are arrays the runtime
/// walks, so the freed entry would stay in them: a removed constructor's
/// pointer would still run.
pub fn frees_fixed_entry(old: &[Vec<AtomState>], taken: &[Vec<bool>], sections: &[OutSec]) -> bool {
    old.iter().zip(taken).any(|(atoms, taken)| {
        atoms.iter().zip(taken).any(|(atom, &taken)| {
            let out = &sections[atom.out_sec as usize];
            !taken
                && bald_macho_core::section_policy(&out.segname, &out.sectname, out.flags)
                    != bald_macho_types::SectionPolicy::Expandable
        })
    })
}

/// The old atoms of objects a patch removes (rustc codegen units that are
/// gone) that no new atom has taken back: their slots are free for the
/// added units' atoms, which are mostly the same items under another unit's
/// name. An edit that moves items between units then reuses their room in
/// place of the section's reserve, which each such edit used to drain by
/// the size of everything that moved (a 29 KiB constant of ripgrep's
/// moved back and forth on each of its dev edit loop's add-function and
/// revert steps, and every third such pair linked in full).
pub struct Gone {
    /// By section and key: the same item, or one of the same contents.
    by_key: rustc_hash::FxHashMap<(u32, u64), Vec<(usize, usize)>>,
    /// By section, smallest slot first.
    by_slot: rustc_hash::FxHashMap<u32, Vec<(u64, usize, usize)>>,
}

impl Gone {
    /// `old` holds every replaced object's old atoms, the removed ones'
    /// from `first`. A pinned atom (one defining a name others reach) and
    /// one another object's copy was folded into are never offered.
    pub fn new(old: &[Vec<AtomState>], first: usize) -> Self {
        let mut by_key: rustc_hash::FxHashMap<(u32, u64), Vec<(usize, usize)>> = rustc_hash::FxHashMap::default();
        let mut by_slot: rustc_hash::FxHashMap<u32, Vec<(u64, usize, usize)>> = rustc_hash::FxHashMap::default();
        for (object, atoms) in old.iter().enumerate().skip(first) {
            for (index, atom) in atoms.iter().enumerate() {
                if atom.pinned || atom.shared {
                    continue;
                }
                by_key.entry((atom.out_sec, atom.key)).or_default().push((object, index));
                by_slot.entry(atom.out_sec).or_default().push((atom.slot, object, index));
            }
        }
        by_slot.values_mut().for_each(|slots| slots.sort_unstable());
        Self { by_key, by_slot }
    }

    /// A free old atom with this `key` in section `out` whose slot holds
    /// `size` bytes at an address `fits`, marked `taken`.
    pub fn same(
        &self,
        (out, key, size): (u32, u64, u64),
        old: &[Vec<AtomState>],
        taken: &mut [Vec<bool>],
        fits: impl Fn(u64) -> bool,
    ) -> Option<(usize, usize)> {
        let found = (self.by_key.get(&(out, key))?.iter().copied()).find(|&(object, index)| {
            !taken[object][index] && old[object][index].slot >= size && fits(old[object][index].addr)
        })?;
        taken[found.0][found.1] = true;
        Some(found)
    }

    /// The smallest free old slot in section `out` that holds `size` bytes
    /// at an address `fits`, marked `taken`.
    pub fn smallest(
        &mut self,
        (out, size): (u32, u64),
        old: &[Vec<AtomState>],
        taken: &mut [Vec<bool>],
        fits: impl Fn(u64) -> bool,
    ) -> Option<(usize, usize)> {
        let slots = self.by_slot.get_mut(&out)?;
        // (Slots taken since are dropped as they are met.)
        slots.retain(|&(_, object, index)| !taken[object][index]);
        let first = slots.partition_point(|&(slot, _, _)| slot < size);
        let at = (first..slots.len()).find(|&at| fits(old[slots[at].1][slots[at].2].addr))?;
        let (_, object, index) = slots.remove(at);
        taken[object][index] = true;
        Some((object, index))
    }
}
