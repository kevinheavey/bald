//! ARM64 branch-range thunks for Mach-O images. A `bl` or `b` reaches
//! +-128 MiB; when the image may be larger, each code atom whose branches
//! may fall short gets an island of thunks right after it, as lld-link and
//! ld64 place theirs. Plain links share reachable thunks across atoms.
//! Incremental links share only within each caller's slot. A branch
//! that reaches its target goes there directly; only the others take the
//! thunk, which reaches anywhere within +-4 GiB through x16.

use anyhow::{Context, Result, bail};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_name_map::NameMap;
use bald_parallel_write::{SharedMut, image::ImageMut};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_macho_core::{Def, MachoPlacements, OutSec, Placement, SectionExtent};
use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, OutputSectionId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::{ARM64_RELOC_ADDEND, ARM64_RELOC_BRANCH26};

pub const THUNK_SIZE: u64 = 12;

/// How far a branch reaches either way.
const REACH: u64 = 1 << 27;

/// The code of a thunk at `at` to `target`: `b` when it reaches, else
/// `adrp`, `add` and `br` through x16, which a call may clobber.
/// Reject unaligned addresses and targets outside ADRP's signed page reach.
pub fn code(at: u64, target: u64) -> Result<[u8; THUNK_SIZE as usize]> {
    match encode(at, target) {
        Ok(bytes) => Ok(bytes),
        Err(EncodingError::Alignment) => bail!("ARM64 branch thunk at {at:#x} has an unaligned target {target:#x}"),
        Err(EncodingError::Range) => bail!("ARM64 branch thunk at {at:#x} cannot reach {target:#x}"),
    }
}

enum EncodingError {
    Alignment,
    Range,
}

#[inline(always)]
fn encode(at: u64, target: u64) -> Result<[u8; THUNK_SIZE as usize], EncodingError> {
    if (at | target) & 3 != 0 {
        return Err(EncodingError::Alignment);
    }
    let (first, second, third): (u32, u32, u32) = if reaches(at, target) {
        let imm26 = (target.wrapping_sub(at) >> 2) as u32 & 0x03ff_ffff;
        (0x1400_0000 | imm26, 0xd420_0000, 0xd420_0000)
    } else {
        // ADRP counts pages: a byte-distance check loses the edge pages.
        let pages = (i128::from(target & !0xfff) - i128::from(at & !0xfff)) >> 12;
        if !(-(1 << 20)..(1 << 20)).contains(&pages) {
            return Err(EncodingError::Range);
        }
        (
            bald_aarch64_encoding::patch_adr(0x9000_0010, pages as i64),
            0x9100_0210 | (((target & 0xfff) as u32) << 10),
            0xd61f_0200,
        )
    };
    let mut bytes = [0; THUNK_SIZE as usize];
    store(&mut bytes, first, second, third);
    Ok(bytes)
}

fn store(out: &mut [u8], first: u32, second: u32, third: u32) {
    Le::put_at::<u32>(out, 0, first);
    Le::put_at::<u32>(out, 4, second);
    Le::put_at::<u32>(out, 8, third);
}

/// A branch's thunk: its offset in its output section, and whether this
/// branch writes it (each thunk has one writer).
#[derive(Clone, Copy)]
struct Slot {
    out_sec: OutputSectionId,
    offset: u64,
    writes: bool,
}

/// Each branch relocation that may need a thunk, by atom and relocation
/// index. Empty when every branch reaches.
#[derive(Default)]
pub struct BranchThunks {
    sites: FxHashMap<(AtomId, u32), Slot>,
    /// The atoms of `sites`: few atoms have one, and most branch often.
    atoms: FxHashSet<AtomId>,
    /// Extra bytes owned by each incremental caller, including alignment.
    pub growth: FxHashMap<AtomId, u64>,
}

impl BranchThunks {
    /// The atoms that thunks lie right after.
    pub fn islands(&self) -> impl Iterator<Item = AtomId> + '_ {
        self.sites.iter().filter(|(_, slot)| slot.writes).map(|(&(atom, _), _)| atom)
    }

    #[cfg(test)]
    /// Routing dependencies in relocation order, including shared slots.
    fn dependencies(&self, atom: AtomId, relocations: usize) -> Vec<(u32, OutputSectionId, u64, bool)> {
        (0..relocations)
            .filter_map(|r| {
                let s = self.sites.get(&(atom, r as u32))?;
                Some((r as u32, s.out_sec, s.offset, s.writes))
            })
            .collect()
    }

    #[cfg(test)]
    /// Disjoint thunk ranges owned by this atom, in relocation order.
    fn output_ranges(&self, atom: AtomId, relocations: usize, sections: &[OutSec]) -> Vec<std::ops::Range<usize>> {
        self.dependencies(atom, relocations)
            .into_iter()
            .filter(|(_, _, _, writes)| *writes)
            .map(|(_, section, offset, _)| {
                let start = (u64::from(sections[section.index()].offset) + offset) as usize;
                start..start + THUNK_SIZE as usize
            })
            .collect()
    }

    fn insert(&mut self, atom: AtomId, relocation: u32, slot: Slot) {
        self.sites.insert((atom, relocation), slot);
        self.atoms.insert(atom);
    }

    /// Whether a branch of `atom` may need a thunk: if none does, each goes
    /// where [`route`] would send it, to its target.
    pub fn routes(&self, atom: AtomId) -> bool {
        self.atoms.contains(&atom)
    }

    pub fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    /// Rebuild an island inside the caller's own slot. A branch without
    /// space must reach directly or relocation declines the patch.
    pub fn patch(
        &mut self,
        object: &MachoObject,
        names: &ObjectNames,
        atom: AtomId,
        placement: bald_macho_core::Placement,
        capacity: u64,
    ) -> Result<u64> {
        let size = object.sections[atom.section().index()].size;
        let start = placement.offset;
        let island = align_up(start + size, 4)?;
        let mut slots = FxHashMap::default();
        for site in sites(object, names, atom) {
            let next = island + slots.len() as u64 * THUNK_SIZE;
            if next + THUNK_SIZE - start > capacity && !slots.contains_key(&site.target) {
                continue;
            }
            self.assign(atom, placement.out_sec, site, next, &mut slots);
        }
        Ok(if slots.is_empty() { size } else { island - start + slots.len() as u64 * THUNK_SIZE })
    }

    fn assign(
        &mut self,
        atom: AtomId,
        out_sec: OutputSectionId,
        site: Site,
        next: u64,
        slots: &mut FxHashMap<Target, u64>,
    ) {
        let offset = *slots.entry(site.target).or_insert(next);
        self.insert(atom, site.relocation, Slot { out_sec, offset, writes: offset == next });
    }
}

/// What a thunk jumps to. Branches to the same name resolve alike, so any
/// object's may share one; with an addend, only one object's branches to
/// the same symbol do. A section-relative branch has its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target {
    Name(NameId),
    Local(ObjectId, SymbolId, i64),
    Unique(AtomId, u32),
}

#[derive(Clone, Copy)]
struct Site {
    relocation: u32,
    offset: u64,
    target: Target,
}

fn sites<'a>(
    object: &'a MachoObject,
    object_names: &'a ObjectNames,
    atom: AtomId,
) -> impl Iterator<Item = Site> + use<'a> {
    let section = &object.sections[atom.section().index()];
    let branches =
        section.relocs.iter().enumerate().filter(|(_, relocation)| relocation.r_type() == ARM64_RELOC_BRANCH26);
    branches.map(move |(index, relocation)| {
        // An addend comes just before its branch.
        let before = index.checked_sub(1).map(|before| section.relocs[before]);
        let addend =
            before.filter(|before| before.r_type() == ARM64_RELOC_ADDEND).map_or(0, |before| before.arm64_addend());
        let index = index as u32;
        let symbol = SymbolId::from_raw(relocation.symbolnum());
        let target = match object.symbols.get(symbol.index()) {
            Some(nlist) if relocation.is_extern() && nlist.is_ext() && addend == 0 => {
                Target::Name(object_names.get(InputSymbolId::new(atom.object(), symbol)))
            }
            Some(_) if relocation.is_extern() => Target::Local(atom.object(), symbol, addend),
            _ => Target::Unique(atom, index),
        };
        Site { relocation: index, offset: relocation.r_address as u64, target }
    })
}

fn align_up(value: u64, alignment: u64) -> Result<u64> {
    value.checked_next_multiple_of(alignment).context("ARM64 branch thunks overflow their section")
}

fn island_shift(islands: &[(u64, u64)], offset: u64) -> u64 {
    let before = islands.partition_point(|&(end, _)| end <= offset);
    before.checked_sub(1).map_or(0, |index| islands[index].1)
}

/// Stub offsets are relative to their section in each provisional layout.
pub struct Stubs<'a> {
    pub section: Option<OutputSectionId>,
    pub names: &'a [NameId],
    pub base: u64,
    pub stride: usize,
}

pub struct Inputs<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub object_names: &'a ObjectNames,
    pub globals: &'a NameMap<Def>,
    pub stubs: [Stubs<'a>; 2],
}

struct SavedSection {
    index: usize,
    extent: SectionExtent,
    parts: Vec<(AtomId, u64)>,
}

/// A round only adds sites. Keep pre-island offsets for the sections that
/// actually grew so a later round never inserts an island on top of another.
#[derive(Default)]
pub struct Planner {
    thunks: BranchThunks,
    sections: Vec<SavedSection>,
    moved: Vec<(AtomId, Placement)>,
    rounds: usize,
    watched: Vec<(AtomId, Vec<Site>)>,
    /// Each section's address and largest island shift when `watched` was
    /// taken, and its largest shift now.
    watched_at: Vec<(u64, u64)>,
    shifts: Vec<u64>,
}

fn destination(
    target: Target,
    inputs: &Inputs<'_>,
    stubs: &NameMap<u64>,
    sections: &[OutSec],
    placements: &MachoPlacements,
) -> Option<u64> {
    let (obj, sect, value) = match target {
        Target::Name(name) => {
            if let Some(&address) = stubs.get(&name) {
                return Some(address);
            }
            // Absolute and synthetic definitions can still change during
            // address assignment. Keep a conservative slot in that case.
            let Def::Section { obj, sect, value } = *inputs.globals.get(&name)? else { return None };
            (obj, sect, value)
        }
        Target::Local(obj, symbol, 0) => {
            let object = &inputs.objects[obj.index()];
            let nlist = object.symbols.get(symbol.index())?;
            if !nlist.is_defined_sect() {
                return None;
            }
            (obj, object.sym_sect[symbol.index()], nlist.n_value)
        }
        // A nonzero addend may cross atom boundaries.
        Target::Local(..) | Target::Unique(..) => return None,
    };
    let atom = AtomId::new(obj, sect);
    let placement = placements.get(atom)?;
    let offset = value.checked_sub(inputs.objects[obj.index()].sections[sect.index()].addr)?;
    sections[placement.out_sec.index()].addr.checked_add(placement.offset)?.checked_add(offset)
}

const MARGIN: u64 = REACH / 16;
fn watched(place: u64, target: u64) -> bool {
    beyond(place, target, MARGIN)
}
/// Whether a branch does not reach with `spare` bytes to spare.
fn beyond(place: u64, target: u64, spare: u64) -> bool {
    let distance = i128::from(target) - i128::from(place);
    let inner = i128::from(REACH - spare);
    !(-inner..inner).contains(&distance)
}
#[test]
fn discarded_branches_cannot_escape_within_budget() {
    let start = REACH * 2;
    for d in [
        -(REACH as i64),
        -((REACH - MARGIN) as i64),
        0,
        (REACH - MARGIN - 4) as i64,
        (REACH - MARGIN) as i64,
        (REACH - 4) as i64,
        REACH as i64,
    ] {
        let target = start.checked_add_signed(d).unwrap();
        if !watched(start, target) {
            assert!(reaches(start + MARGIN / 2, target - MARGIN / 2));
            assert!(reaches(start - MARGIN / 2, target + MARGIN / 2));
        }
    }
    assert!(watched(0, REACH - 4));
    assert!(watched(REACH, 0));
    assert!(!watched(0, 4));
}
fn reaches(place: u64, target: u64) -> bool {
    let distance = i128::from(target) - i128::from(place);
    (-i128::from(REACH)..i128::from(REACH)).contains(&distance)
}

/// The islands of a section, whose code atoms with branches `parts` lists by
/// offset: the original end of each such atom, and the bytes inserted there
/// and before it. The code atoms are disjoint, so their ends are sorted.
fn place_islands(
    thunks: &mut BranchThunks,
    parts: Vec<(u64, AtomId, Vec<Site>)>,
    objects: &[MachoObject],
    (out_sec, alignment): (OutputSectionId, u64),
    incremental: bool,
) -> Result<(Vec<(u64, u64)>, u64)> {
    // The latest thunk for each target, by final offset.
    let mut latest: FxHashMap<Target, u64> = FxHashMap::default();
    let mut islands: Vec<(u64, u64)> = Vec::new();
    let mut shift = 0u64;
    for (offset, atom, sites) in parts {
        let size = objects[atom.object().index()].sections[atom.section().index()].size;
        let end = offset + size;
        let island = align_up(end + shift, 4)?;
        let mut slots: FxHashMap<Target, u64> = FxHashMap::default();
        for site in sites {
            let at = offset + shift + site.offset;
            // Keep a margin for the islands this one's reuse cannot see.
            let reach = REACH - (REACH >> 3);
            if let Some(&slot) = latest.get(&site.target)
                && at - slot < reach
                && !slots.contains_key(&site.target)
            {
                let writes = false;
                let offset = slot;
                thunks.insert(atom, site.relocation, Slot { out_sec, offset, writes });
                continue;
            }
            let next = island + slots.len() as u64 * THUNK_SIZE;
            thunks.assign(atom, out_sec, site, next, &mut slots);
        }
        if slots.is_empty() {
            continue;
        }
        let used = island - (end + shift) + slots.len() as u64 * THUNK_SIZE;
        let inserted = align_up(used, alignment)?;
        if incremental {
            thunks.growth.insert(atom, inserted);
        } else {
            latest.extend(slots);
        }
        shift = (shift.checked_add(inserted)).context("ARM64 branch thunks overflow")?;
        islands.push((end, shift));
    }
    Ok((islands, shift))
}

impl Planner {
    pub fn finish(self) -> BranchThunks {
        self.thunks
    }

    /// Called after layout and GOT growth. Return true when placement
    /// changed, so every branch is checked against the new addresses.
    pub fn extend(
        &mut self,
        par: &bald_par::Par,
        inputs: Inputs<'_>,
        out_secs: &mut [OutSec],
        placements: &mut MachoPlacements,
        original: Option<&mut [SectionExtent]>,
    ) -> Result<bool> {
        // Incremental layout supplies the extents before tail reserves.
        // Its patches can clear a caller's whole slot, so no other atom
        // may branch into that caller's island.
        let incremental = original.is_some();
        let mut low = u64::MAX;
        let mut high = 0;
        for section in out_secs.iter() {
            low = low.min(section.addr);
            high = high.max(section.addr.saturating_add(section.extent.allocated()));
        }
        if high.saturating_sub(low) < REACH {
            return Ok(false);
        }
        let mut stubs = NameMap::default();
        for group in &inputs.stubs {
            if let Some(section) = group.section {
                let base = out_secs[section.index()].addr + group.base;
                for (i, &name) in group.names.iter().enumerate() {
                    stubs.insert(name, base + (i * group.stride) as u64);
                }
            }
        }
        let objects = inputs.objects;
        // For a fixed link, targets, stub indices and atom identities stay
        // fixed. An endpoint moves with its section, less at most the old
        // island shift and plus at most the new one, and a distance changes
        // by no more than the range of those moves. Rebuild before that
        // could use up a discarded site's slack.
        self.shifts.resize(out_secs.len(), 0);
        let moves = out_secs.iter().zip(&self.watched_at).zip(&self.shifts);
        let (back, forth) = moves.fold((0, 0), |(back, forth), ((section, &(addr, before)), &now)| {
            let delta = i128::from(section.addr) - i128::from(addr);
            (delta.saturating_sub(before.into()).min(back), delta.saturating_add(now.into()).max(forth))
        });
        if self.watched_at.len() != out_secs.len() || forth - back > i128::from(MARGIN) || self.rounds >= 8 {
            self.watched_at = out_secs.iter().map(|s| s.addr).zip(self.shifts.iter().copied()).collect();
            self.watched.clear();
            let (rounds, thunks) = (self.rounds, &self.thunks);
            for section in out_secs.iter().filter(|s| !s.zerofill) {
                let found = par.iter(&section.parts).with_min_len(256).filter_map(|&(atom, offset)| {
                    let branches: Vec<_> = sites(&objects[atom.object().index()], inputs.object_names, atom)
                        .filter(|site| {
                            rounds >= 8
                                || thunks.sites.contains_key(&(atom, site.relocation))
                                || destination(site.target, &inputs, &stubs, out_secs, placements)
                                    .is_none_or(|to| watched(section.addr + offset + site.offset, to))
                        })
                        .collect();
                    (!branches.is_empty()).then_some((atom, branches))
                });
                par.extend(&mut self.watched, found);
            }
        }
        let mut by_section: Vec<Vec<_>> = (0..out_secs.len()).map(|_| Vec::new()).collect();
        let mut changed = false;
        let (rounds, thunks) = (self.rounds, &self.thunks);
        // Islands push further branches out of reach. Thunks for those that
        // hardly reach now save rounds; one goes direct if it still reaches.
        // Later rounds spare less, or their thunks would call for more.
        let spare = if incremental { MARGIN / 4 * 3 } else { 1 << 16 };
        let spare = spare >> (4 * rounds).min(63);
        let checked: Vec<_> = (par.iter(&self.watched).with_min_len(256))
            .map(|&(atom, ref candidates)| {
                let pl = placements.get(atom).context("missing watched ARM64 branch placement")?;
                let from = out_secs[pl.out_sec.index()].addr + pl.offset;
                let mut added = false;
                let required: Vec<_> = (candidates.iter().copied())
                    .filter(|site| {
                        if thunks.sites.contains_key(&(atom, site.relocation)) {
                            return true;
                        }
                        let new = rounds >= 8
                            || destination(site.target, &inputs, &stubs, out_secs, placements)
                                .is_none_or(|to| beyond(from + site.offset, to, spare));
                        added |= new;
                        new
                    })
                    .collect();
                Ok((pl.out_sec.index(), added, (pl.offset, atom, required)))
            })
            .collect::<Result<_>>()?;
        for (index, added, part) in checked {
            changed |= added;
            if !part.2.is_empty() {
                by_section[index].push(part);
            }
        }
        if !changed {
            return Ok(false);
        }
        self.rounds += 1;
        if let Some(sizes) = original.as_deref() {
            for (section, &size) in out_secs.iter_mut().zip(sizes) {
                section.extent = size;
            }
        }
        for SavedSection { index, extent, parts } in self.sections.drain(..) {
            out_secs[index].extent = extent;
            out_secs[index].parts = parts;
        }
        for (atom, placement) in self.moved.drain(..) {
            placements.set(atom, Some(placement));
        }
        self.shifts.fill(0);
        let mut thunks = BranchThunks::default();
        for (index, mut parts) in by_section.into_iter().enumerate() {
            if parts.is_empty() {
                continue;
            }
            for (offset, atom, _) in &mut parts {
                *offset = placements.get(*atom).context("missing ARM64 branch placement")?.offset;
            }
            parts.sort_unstable_by_key(|&(offset, ..)| offset);
            self.sections.push(SavedSection {
                index,
                extent: out_secs[index].extent,
                parts: out_secs[index].parts.clone(),
            });
            let out_sec = OutputSectionId::from_usize_unchecked(index);
            let alignment = 1u64
                .checked_shl(out_secs[index].align_pow2)
                .context("Mach-O section alignment exponent is too large")?
                .max(4);
            let (islands, shift) = place_islands(&mut thunks, parts, objects, (out_sec, alignment), incremental)?;
            self.shifts[index] = shift;
            let moved = |offset| island_shift(&islands, offset);
            // Folded atoms share their representative's placement, so every
            // placement in the section moves, not just its parts.
            let rows: Vec<_> = placements.entries.iter_mut().enumerate().collect();
            let before = par.into_iter(rows).flat_map_iter(|(object, row)| {
                row.iter_mut().enumerate().filter_map(move |(section, slot)| {
                    let placement = slot.as_mut().filter(|placement| placement.out_sec == out_sec)?;
                    let before = *placement;
                    placement.offset += moved(placement.offset);
                    Some((AtomId::from_indices_unchecked(object, section), before))
                })
            });
            par.extend(&mut self.moved, before);
            let section = &mut out_secs[index];
            for (_, offset) in &mut section.parts {
                *offset += moved(*offset);
            }
            section.extent =
                (section.extent.allocated().checked_add(shift)).context("ARM64 branch thunks overflow")?.into();
        }
        if let Some(sizes) = original {
            for (size, section) in sizes.iter_mut().zip(out_secs) {
                *size = section.extent;
            }
        }
        self.thunks = thunks;
        Ok(true)
    }
}

#[test]
fn signed_reach_has_asymmetric_endpoints() {
    assert!(reaches(REACH, 0));
    assert!(!reaches(REACH + 4, 0));
    assert!(reaches(0, REACH - 4));
    assert!(!reaches(0, REACH));
}

/// Whether a branch at `place` can go to `target` without a thunk.
fn direct(place: u64, target: u64) -> bool {
    (place ^ target) & 3 == 0 && reaches(place, target)
}

/// The image, for the thunks that branches write while their sections are
/// relocated.
#[derive(Clone, Copy)]
pub struct Islands<'a>(SharedMut<'a, u8>);

impl<'a> Islands<'a> {
    /// # Safety
    ///
    /// While [`route`] may use this, no section is relocated twice at once,
    /// and nothing else accesses the thunks of its `BranchThunks`, which lie
    /// between the sections. Each thunk has one writer.
    #[inline]
    pub unsafe fn new(image: SharedMut<'a, u8>) -> Self {
        Self(image)
    }
}

/// Write the thunk at `at` to `target`, which lies at `field` in the file.
fn write(image: &mut ImageMut<'_>, field: usize, at: u64, target: u64) -> Result<()> {
    let Some(bytes) = image.get_mut(field..field + THUNK_SIZE as usize) else {
        bail!("an ARM64 branch thunk lies outside the image");
    };
    bytes.copy_from_slice(&code(at, target)?);
    Ok(())
}

/// The address the branch at `place` in `atom` (relocation `relocation`)
/// to `target` goes to: the target when in reach, else its thunk. The
/// branch that writes a thunk writes it even when it reaches the target.
pub fn route(
    image: Islands<'_>,
    out_secs: &[OutSec],
    thunks: &BranchThunks,
    (atom, relocation): (AtomId, usize),
    place: u64,
    target: u64,
) -> Result<u64> {
    let Some(slot) = thunks.sites.get(&(atom, relocation as u32)) else {
        return Ok(target);
    };
    let section = &out_secs[slot.out_sec.index()];
    let thunk = section.addr + slot.offset;
    if slot.writes {
        let field = usize::try_from(u64::from(section.offset) + slot.offset)?;
        // SAFETY: only this branch writes the thunk, as `Islands` promises.
        let mut image = unsafe { ImageMut::from_shared(image.0) };
        write(&mut image, field, thunk, target)?;
    }
    Ok(if direct(place, target) { target } else { thunk })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn island_shifts_include_islands_at_the_placement_boundary() {
        let islands = [(16, 12), (40, 24), (72, 48)];
        assert_eq!(island_shift(&[], 100), 0);
        for (offset, shift) in [(0, 0), (15, 0), (16, 12), (39, 12), (40, 24), (71, 24), (72, 48), (100, 48)] {
            assert_eq!(island_shift(&islands, offset), shift, "offset {offset}");
        }
    }

    #[test]
    fn owned_thunks_and_shared_routes_have_distinct_replay_dependencies() {
        let atom = AtomId::from_indices_unchecked(0, 0);
        let mut thunks = BranchThunks::default();
        let section = OutputSectionId::from_usize_unchecked(0);
        thunks.sites.insert((atom, 0), Slot { out_sec: section, offset: 8, writes: true });
        thunks.sites.insert((atom, 2), Slot { out_sec: section, offset: 8, writes: false });
        let sections = vec![OutSec {
            segname: "__TEXT".into(),
            sectname: "__text".into(),
            flags: 0,
            align_pow2: 2,
            extent: 20u64.into(),
            addr: 0x1000,
            offset: 32,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: vec![],
        }];
        assert_eq!(thunks.output_ranges(atom, 3, &sections), vec![40..52]);
        let dependencies = thunks.dependencies(atom, 3);
        assert_eq!(dependencies.len(), 2);
        assert_eq!(dependencies[0], (0, section, 8, true));
        assert_eq!(dependencies[1], (2, section, 8, false));
        let mut output = [0u8; 52];
        route(islands(&mut output), &sections, &thunks, (atom, 0), 0x1000, 0x2000).unwrap();
        assert_eq!(&output[40..52], &code(0x1008, 0x2000).unwrap());
        assert_eq!(route(islands(&mut output), &sections, &thunks, (atom, 2), 0x1000, 0x2000_0000).unwrap(), 0x1008);
        assert_eq!(&output[40..52], &code(0x1008, 0x2000).unwrap());
    }

    #[test]
    fn thunks_branch_directly_or_through_x16() {
        let near = code(0x1000, 0x2000).unwrap();
        assert_eq!(Le::get_at::<u32>(&near, 0), 0x1400_0400);
        let far = code(0x1_0000_1000, 0x1_2000_2abc).unwrap();
        let word = |index: usize| u32::from_le_bytes(far[index * 4..][..4].try_into().unwrap());
        assert_eq!(word(0) & 0x9f00_001f, 0x9000_0010);
        assert_eq!(bald_aarch64_encoding::adr_immediate(word(0)), 0x2_0001);
        assert_eq!(word(1), 0x9100_0210 | (0xabc << 10));
        assert_eq!(word(2), 0xd61f_0200);
    }

    fn islands(image: &mut [u8]) -> Islands<'_> {
        // SAFETY: nothing else uses the image.
        unsafe { Islands::new(SharedMut::new(image)) }
    }

    fn routed_thunk(at: u64, target: u64) -> Result<[u8; 12]> {
        let atom = AtomId::from_indices_unchecked(0, 0);
        let section = OutSec {
            segname: "__TEXT".into(),
            sectname: "__text".into(),
            flags: 0,
            align_pow2: 2,
            extent: 12u64.into(),
            addr: at,
            offset: 0,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: Vec::new(),
        };
        let mut thunks = BranchThunks::default();
        thunks.insert(atom, 0, Slot { out_sec: OutputSectionId::from_usize_unchecked(0), offset: 0, writes: true });
        let mut output = [0; 12];
        route(islands(&mut output), &[section], &thunks, (atom, 0), at - 4, target)?;
        Ok(output)
    }

    #[test]
    fn forward_thunk_range_is_measured_in_pages() {
        // Fewer than 4 GiB of bytes, but 2^20 pages: ADRP cannot encode it.
        let at = 0x1_0000_1ffc;
        let target = 0x2_0000_1ff8;
        assert!(target - at < 1 << 32);
        assert!(routed_thunk(at, target).is_err());
    }

    #[test]
    fn backward_thunk_range_includes_the_whole_last_page() {
        let at = 0x2_0000_1ffc;
        let target = 0x1_0000_1000;
        assert!(at - target > 1 << 32);
        let bytes = routed_thunk(at, target).unwrap();
        let adrp = Le::get_at::<u32>(&bytes, 0);
        assert_eq!(bald_aarch64_encoding::adr_immediate(adrp), -(1 << 20));
    }
}
