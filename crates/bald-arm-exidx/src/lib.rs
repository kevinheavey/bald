//! 32-bit ARM's `.ARM.exidx`, which the EHABI unwinder binary-searches.
//!
//! Each entry is a PREL31 offset to the first function it covers (up to the
//! next entry's), then `EXIDX_CANTUNWIND`, an inline unwind description
//! (bit 31 set) or a PREL31 offset to an `.ARM.extab` record. The search
//! needs entries sorted and believes each covers everything up to the next,
//! so, as GNU ld does, the link adds a CANTUNWIND entry for code no input
//! describes (hand-written assembly, linker thunks) and one after the end of
//! the text. GNU ld also drops a CANTUNWIND after a CANTUNWIND and, under
//! `--merge-exidx-entries`, an inline description equal to the previous one,
//! inputs' entries included, so the table can be smaller than its inputs.
//!
//! The table is whatever output section the `SHT_ARM_EXIDX` inputs went to
//! (STM32CubeIDE's script calls it `.ARM`). Layout sizes it ([`reserve`],
//! [`reserve_thunks`]) before addresses are known, deleting the input
//! entries the walk drops (`bald_arm_exidx_elide`); [`finish`] rewrites the
//! relocated table sorted, complete and merged. Spare slots
//! repeat coverage at real code addresses. A script that splits the inputs
//! over several output sections gets each sorted in place, the first taking
//! the added entries.

#[cfg(test)]
mod tests;

use anyhow::Result;
use bald_elf_arm::{EXIDX_CANTUNWIND, SHT_ARM_EXIDX};
use bald_elf_types::{EM_ARM, SHF_ALLOC, SHF_EXECINSTR};
use bald_folded_sections::FoldedSections;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement};
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const NAME: &[u8] = b".ARM.exidx";
pub type RelocationOffsets = Vec<(u64, Option<u64>)>;
type Written = Vec<(u64, u64, u32, Option<u64>)>;

fn is_table(section: &OutputSection) -> bool {
    section.sh_type == SHT_ARM_EXIDX && section.flags & SHF_ALLOC != 0
}

/// Whether the link is 32-bit ARM's: elsewhere the type is another's
/// (x86-64's `.eh_frame` may be `SHT_X86_64_UNWIND`).
pub fn arm(files: &[FileRef]) -> bool {
    files.iter().any(|file| file.e_machine == EM_ARM)
}

/// The table that takes the entries the link adds and the PT_ARM_EXIDX
/// segment: `.ARM.exidx`, or else the first output section of unwind
/// tables.
fn exidx_section(outsecs: &[OutputSection]) -> Option<usize> {
    let mut tables = (outsecs.iter().enumerate()).filter(|(_, section)| is_table(section));
    let first = tables.clone().next()?.0;
    Some(tables.find(|(_, section)| &*section.name == NAME).map_or(first, |(index, _)| index))
}

// A firmware script can keep unwind inputs in an ordinary executable
// output. Reuse its input summary only when no dedicated table exists.
fn script_table(
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &[OutputSection],
    plans: &[ScriptSecPlan],
) -> Option<usize> {
    exidx_section(outsecs).or_else(|| {
        plans.iter().find_map(|plan| {
            (outsecs[plan.out_sec].flags & SHF_ALLOC != 0
                && plan.items.iter().any(|item| {
                    if let ScriptItem::Input { section, .. } = item {
                        files[section.file().index()].sections[section.section().index()].sh_type == SHT_ARM_EXIDX
                            && placements[section.file().index()][section.section().index()].out_sec.output_section()
                                == Some(plan.out_sec)
                    } else {
                        false
                    }
                }))
            .then_some(plan.out_sec.index())
        })
    })
}

/// Whether `.ARM.exidx` input `index` describes its code from the start.
/// Code before the first entry would otherwise be read as the end of the
/// previous section's last function, so GNU ld covers such a prefix with a
/// CANTUNWIND entry (its unwind-mix test, gold PR 19611); so does Bald in
/// every personality, though ld.lld 18 does not. PREL31 addends are
/// normalized by input parsing.
pub fn covers_start(obj: &FileRef, index: usize) -> bool {
    obj.relas_for(index)
        .ok()
        .and_then(|rows| rows.iter().find(|rela| rela.r_offset == 0 && rela.rtype() == bald_elf_arm::R_ARM_PREL31))
        .is_none_or(|rela| {
            obj.symbols
                .get(rela.sym() as usize)
                .is_none_or(|symbol| symbol.st_value.wrapping_add_signed(rela.r_addend) & !1 == 0)
        })
}

/// Executable input sections no `.ARM.exidx` input describes, as (output
/// section, offset) in file and section order.
fn uncovered(
    par: &Par,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &[OutputSection],
    order: &FxHashMap<InputSectionId, u64>,
    folded: Option<&FoldedSections>,
) -> Vec<(usize, u64)> {
    par.iter(files)
        .zip(placements)
        .enumerate()
        .flat_map_iter(|(file, (obj, placements))| {
            let mut covered = vec![false; placements.len()];
            for (index, section) in obj.sections.iter().enumerate() {
                if section.sh_type == SHT_ARM_EXIDX
                    && placements[index].out_sec.output_section().is_some()
                    && let Some(flag) = covered.get_mut(section.sh_link as usize)
                {
                    *flag |= covers_start(obj, index);
                }
            }
            placements
                .iter()
                .enumerate()
                .filter_map(move |(index, placement)| {
                    if folded.is_some_and(|folded| folded.contains(&InputSectionId::from_usize_unchecked(file, index)))
                    {
                        return None;
                    }
                    let output = placement.out_sec.output_section()?.index();
                    let code = outsecs[output].flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR;
                    (code
                        && obj.sections[index].sh_type != SHT_ARM_EXIDX
                        && !covered[index]
                        && obj.section_geometry(index).0 != 0)
                        .then(|| {
                            (
                                output,
                                order
                                    .get(&InputSectionId::from_usize_unchecked(file, index))
                                    .copied()
                                    .unwrap_or(placement.offset),
                            )
                        })
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// What an entry's second word says, as ld's merging walk compares it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Description {
    CantUnwind,
    Inline(u32),
    Table,
}

fn unwind_kind(word: u32, table_reference: bool) -> Description {
    match word {
        _ if table_reference => Description::Table,
        EXIDX_CANTUNWIND => Description::CantUnwind,
        inline if inline & 0x8000_0000 != 0 => Description::Inline(inline),
        _ => Description::Table,
    }
}

/// GNU ld's elision (`elf32_arm_fix_exidx_coverage`), one entry at a time.
struct Walk {
    last: Option<Description>,
    merge: bool,
}

impl Walk {
    fn keeps(&mut self, unwind: Description) -> bool {
        let elide = match unwind {
            Description::CantUnwind => self.last == Some(Description::CantUnwind),
            Description::Inline(_) => self.merge && self.last == Some(unwind),
            Description::Table => false,
        };
        self.last = Some(unwind);
        !elide
    }
}

/// Grow `table` by `bytes` of entries the link adds. A script body lays the
/// table out afresh at its final address, so the room goes there too,
/// after its last unwind input: what the body assigns after those inputs,
/// `__exidx_end = .` included, then covers the added entries, as in GNU ld
/// and ld.lld.
#[expect(clippy::wildcard_enum_match_arm)]
fn grow(files: &[FileRef], plans: &mut [ScriptSecPlan], outsecs: &mut [OutputSection], table: usize, bytes: u64) {
    outsecs[table].size += bytes;
    let plan = plans.iter_mut().find(|plan| plan.out_sec.index() == table);
    let last = (plan.into_iter().flat_map(|plan| plan.items.iter_mut()))
        .filter_map(|item| match item {
            ScriptItem::Input { section, advance, .. }
                if files[section.file().index()].sections[section.section().index()].sh_type == SHT_ARM_EXIDX =>
            {
                Some(advance)
            }
            _ => None,
        })
        .last();
    if let Some(advance) = last {
        *advance += bytes;
    }
}

/// Per table: (output section, offset, entry order, what it says, the
/// input (file, section) it comes from or [`NO_INPUT`]) for every entry
/// the table will hold, in no order. Synthetic coverage has order zero;
/// inputs and used thunks have one-based order.
type Entries = Vec<Entry>;
type Entry = (u32, u64, u32, Description, (u32, u32));
/// Input entries a walk drops, as (file, section, entry).
type Dropped = Vec<(usize, usize, usize)>;

const NO_INPUT: (u32, u32) = (u32::MAX, u32::MAX);

/// Each table's entries, with how many its inputs bring less those
/// `deleted`, and which table takes the entries the link adds; none when
/// the link has no table.
#[expect(clippy::wildcard_enum_match_arm)]
fn table_entries(
    par: &Par,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &[OutputSection],
    plans: &[ScriptSecPlan],
    (embedded, deleted): (Option<usize>, &Deletions),
) -> Option<(usize, Vec<(Entries, u64)>)> {
    let exidx = embedded.or_else(|| script_table(files, placements, outsecs, plans)).filter(|_| arm(files))?;
    let order: FxHashMap<_, _> = plans
        .iter()
        .flat_map(|plan| plan.items.iter().enumerate())
        .filter_map(|(at, item)| match item {
            ScriptItem::Input { section, .. } => Some((*section, at as u64)),
            _ => None,
        })
        .collect();
    let mut tables: Vec<(Entries, u64)> = vec![(Vec::new(), 0); outsecs.len()];
    tables[exidx].0 = uncovered(par, files, placements, outsecs, &order, None)
        .into_iter()
        .map(|(output, offset)| (output as u32, offset, 0, Description::CantUnwind, NO_INPUT))
        .collect();
    // Per file, in parallel: (table, entries kept) per input, and its entries.
    type FileEntries = (Vec<(usize, u64)>, Vec<(usize, Entry)>);
    let per_file: Vec<FileEntries> = (par.iter(files).zip(placements).enumerate())
        .map(|(file, (obj, placements))| {
            let (mut counts, mut entries) = (Vec::new(), Vec::new());
            for (index, section) in obj.sections.iter().enumerate() {
                let Some(table) = placements[index].out_sec.output_section().map(|output| output.index()) else {
                    continue;
                };
                if section.sh_type != SHT_ARM_EXIDX || outsecs[table].flags & SHF_ALLOC == 0 {
                    continue;
                }
                let count = (section.sh_size / 8) as usize;
                let id = InputSectionId::from_usize_unchecked(file, index);
                counts.push((table, count as u64 - deleted.total(id) / 8));
                let text = placements.get(section.sh_link as usize);
                let Some((output, offset)) = text.and_then(|placement| {
                    Some((
                        placement.out_sec.output_section()?.index(),
                        order
                            .get(&InputSectionId::from_usize_unchecked(file, section.sh_link as usize))
                            .copied()
                            .unwrap_or(placement.offset),
                    ))
                }) else {
                    continue;
                };
                let bytes = obj.section_bytes(index).unwrap_or_default();
                let references = table_references(
                    count,
                    obj.relas_for(index).into_iter().flat_map(|rows| rows.iter()).map(|rela| rela.r_offset),
                );
                for (entry, referenced) in references.into_iter().enumerate() {
                    let at = entry * 8 + 4;
                    let word = bytes.get(at..at + 4).map_or(0, |b| {
                        let b = b.try_into().unwrap();
                        if obj.big_endian { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }
                    });
                    let kind = unwind_kind(word, referenced);
                    let input = (file as u32, index as u32);
                    entries.push((table, (output as u32, offset, entry as u32 + 1, kind, input)));
                }
            }
            (counts, entries)
        })
        .collect();
    for (counts, entries) in per_file {
        for (table, count) in counts {
            tables[table].1 += count;
        }
        for (table, entry) in entries {
            tables[table].0.push(entry);
        }
    }
    Some((exidx, tables))
}

// Whether each entry's unwind word has an extab relocation. Offsets may be
// unsorted, duplicated, or refer to a different field.
fn table_references(count: usize, offsets: impl Iterator<Item = u64>) -> Vec<bool> {
    let mut references = vec![false; count];
    for offset in offsets {
        if offset % 8 == 4
            && let Ok(entry) = usize::try_from(offset / 8)
            && let Some(referenced) = references.get_mut(entry)
        {
            *referenced = true;
        }
    }
    references
}

/// The entries a table needs room for: those ld's walk keeps within each
/// output section of code, and the terminating CANTUNWIND in the table
/// that takes it, but never less than the inputs' own entries layout
/// keeps (`copied`), which are placed in the table at their offsets.
fn room(par: &Par, entries: &mut Entries, copied: u64, terminated: bool, merge: bool) -> u64 {
    walk(par, entries, terminated, merge, false).0.0.max(copied)
}

/// How many entries ld's walk keeps, and, when `dropping`, the input
/// entries it drops, as (file, section, entry), for layout to delete those
/// it can. Before the first input or used thunk the unwinder already has
/// no program, so synthetic prefix coverage needs no room.
/// Also says whether every output section's last entry is a CANTUNWIND.
fn walk(par: &Par, entries: &mut Entries, terminated: bool, merge: bool, dropping: bool) -> ((u64, bool), Dropped) {
    // Stable, so an entry listed first stays first at its offset.
    par.sort_by_key(entries, |&(output, offset, entry, ..)| (output, offset, entry));
    let mut kept = u64::from(terminated);
    let mut walk = Walk { last: None, merge };
    let mut run = None;
    let mut described = false;
    let mut dropped = Vec::new();
    let mut runs_end_unwinding = false;
    for &(output, _, order, kind, input) in entries.iter() {
        if run != Some(output) {
            runs_end_unwinding |= walk.last.is_some_and(|last| last != Description::CantUnwind);
            run = Some(output);
            walk.last = None;
        }
        described |= order != 0;
        if !described {
            continue;
        }
        if walk.keeps(kind) {
            kept += 1;
        } else if dropping && input != NO_INPUT {
            dropped.push((input.0 as usize, input.1 as usize, order as usize - 1));
        }
    }
    runs_end_unwinding |= walk.last != Some(Description::CantUnwind);
    ((kept, !runs_end_unwinding), dropped)
}

/// Size each table for the entries ld's walk keeps within each output
/// section of code: delete the input entries it drops, and grow the table
/// by the entries the link adds to it — for the first, a CANTUNWIND for
/// each piece of undescribed code and the terminating one. Returns the
/// deletions.
pub fn reserve(
    files: &[FileRef],
    placements: &mut [&mut [Placement]],
    outsecs: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    (merge, lld): (bool, bool),
) -> Deletions {
    bald_par::temp_root(|par| {
        let mut deletions = Deletions::default();
        let Some((exidx, tables)) = table_entries(par, files, placements, outsecs, plans, (None, &deletions)) else {
            return deletions;
        };
        for (table, (mut entries, copied)) in tables.into_iter().enumerate() {
            if table != exidx && copied == 0 {
                continue;
            }
            let ((mut kept, cantunwind_last), dropped) =
                walk(par, &mut entries, table == exidx, merge, is_table(&outsecs[table]));
            // GNU ld's terminating CANTUNWIND follows the last entry in address
            // order, which ends one of the sections: after a CANTUNWIND its walk
            // drops it, as [`finish`] does (GNU ld PR 19106). ld.lld always
            // appends its sentinel.
            kept -= u64::from(!lld && table == exidx && cantunwind_last);
            let copied = copied
                - bald_arm_exidx_elide::remove(
                    par,
                    files,
                    placements,
                    (outsecs, plans),
                    table,
                    dropped,
                    &mut deletions,
                );
            grow(files, plans, outsecs, table, (kept.max(copied) - copied) * 8);
        }
        deletions
    })
}

/// Grow the table by the entries the thunk groups at `groups` (output
/// section, offset before the thunks go in) add: [`finish`] says no thunk
/// can be unwound through, and ld's walk drops that CANTUNWIND after
/// another, as for a group after code no input describes. A group can also
/// keep an entry merging dropped, so the room is the walk's count with the
/// groups less that without, under either merging, as [`reserve`] counts.
pub fn reserve_thunks(files: &[FileRef], bin: &mut Bin<'_>, groups: &[(OutputSectionId, u64)]) {
    if groups.is_empty() {
        return;
    }
    bald_par::temp_root(|par| {
        let outsecs = &bin.outsecs.secs;
        let embedded = script_table(files, &bin.placements, outsecs, &bin.script_plans);
        let deleted = &bin.arm_exidx_deletions;
        let Some((exidx, mut tables)) = table_entries(par, files, &bin.placements, outsecs, &[], (embedded, deleted))
        else {
            return;
        };
        let (mut entries, copied) = std::mem::take(&mut tables[exidx]);
        // A group goes before the input section at its offset.
        let thunks =
            groups.iter().map(|&(output, offset)| (output.get(), offset, 1, Description::CantUnwind, NO_INPUT));
        let mut with: Entries = thunks.chain(entries.iter().copied()).collect();
        let bytes = [false, true]
            .into_iter()
            .map(|merge| {
                // The first walk sorts each list in place; the second finds it sorted.
                room(par, &mut with, copied, true, merge).saturating_sub(room(par, &mut entries, copied, true, merge))
            })
            .max()
            .unwrap_or(0)
            * 8;
        grow(files, &mut bin.script_plans, &mut bin.outsecs.secs, exidx, bytes);
    })
}

/// ARM's PREL31 field is a signed 31-bit displacement in the 32-bit address space.
fn in_prel31(target: u64, place: u64) -> bool {
    let delta = i64::from(target.wrapping_sub(place) as i32);
    (-0x4000_0000..0x4000_0000).contains(&delta)
}

fn text_end(outsecs: &[OutputSection], table: Option<u64>) -> Option<u64> {
    outsecs
        .iter()
        .filter(|s| s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR)
        .map(|s| s.addr + s.size)
        .filter(|&end| table.is_none_or(|at| in_prel31(end, at)))
        .max()
}

/// LLD excludes distant undescribed code from its unwind table. Addresses
/// are now known; shrink its synthetic reservation and replay the script.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn refine(
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    (merge, deleted): (bool, &Deletions),
) -> bool {
    bald_par::temp_root(|par| {
        let Some(exidx) = script_table(files, placements, outsecs, plans) else {
            return false;
        };
        let table = outsecs[exidx].addr;
        if outsecs
            .iter()
            .filter(|s| s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR)
            .all(|s| in_prel31(s.addr, table) && in_prel31(s.addr + s.size, table))
        {
            return false;
        }
        let Some((_, mut tables)) = table_entries(par, files, placements, outsecs, &[], (Some(exidx), deleted)) else {
            return false;
        };
        let distant: FxHashSet<_> = uncovered(par, files, placements, outsecs, &FxHashMap::default(), None)
            .into_iter()
            .filter(|&(output, offset)| !in_prel31(outsecs[output].addr + offset, table))
            .collect();
        let terminated = text_end(outsecs, Some(table)).is_some();
        if distant.is_empty() && terminated {
            return false;
        }
        let (entries, copied) = &mut tables[exidx];
        let old = room(par, entries, *copied, true, merge);
        entries.retain(|&(output, offset, ..)| !distant.contains(&(output as usize, offset)));
        let new = room(par, entries, *copied, terminated, merge);
        let bytes = old.saturating_sub(new) * 8;
        if bytes == 0 {
            return false;
        }
        outsecs[exidx].size -= bytes;
        if let Some(advance) = plans.iter_mut().find(|p| p.out_sec.index() == exidx).and_then(|plan| {
            plan.items.iter_mut().rev().find_map(|item| match item {
                ScriptItem::Input { section, advance, .. }
                    if files[section.file().index()].sections[section.section().index()].sh_type == SHT_ARM_EXIDX =>
                {
                    Some(advance)
                }
                _ => None,
            })
        }) {
            *advance -= bytes;
        }
        true
    })
}

fn prel31(word: u32, at: u64) -> u64 {
    at.wrapping_add((((word << 1) as i32) >> 1) as i64 as u64)
}

/// Rewrite the relocated tables in `out` (indexed by file offset) sorted by
/// address and completed with the entries [`reserve`] and
/// [`reserve_thunks`] made room for, CANTUNWIND for `thunks` (their
/// addresses) among them. Their words are data, big-endian (`big`) in an
/// armeb image.
#[expect(clippy::too_many_arguments)]
pub fn finish(
    out: &mut [u8],
    (files, folded, deleted): (&[FileRef], &FoldedSections, &Deletions),
    placements: &[&mut [Placement]],
    outsecs: &[OutputSection],
    spans: &[(OutputSectionId, u64, u64)],
    thunks: &[u64],
    (big, merge, lld): (bool, bool, bool),
    track: bool,
) -> Result<RelocationOffsets> {
    bald_par::temp_root(|par| {
        let word = |bytes: &[u8]| {
            let bytes = bytes[..4].try_into().unwrap();
            if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) }
        };
        let Some(exidx) = exidx_section(outsecs)
            .or_else(|| {
                spans
                    .iter()
                    .find_map(|(section, _, _)| (outsecs[*section].flags & SHF_ALLOC != 0).then_some(section.index()))
            })
            .filter(|_| arm(files))
        else {
            return Ok(Vec::new());
        };
        let mut written = Vec::new();
        // (function, unwind word, extab address, an input's own entry) per
        // table: an extab reference is kept absolute until its final position
        // is known.
        type Entry = (u64, u32, Option<u64>, bool);
        type Original = (u64, u64, u32, Option<u64>);
        type FileEntries = (Vec<(usize, Entry)>, Vec<Original>);
        let mut tables: Vec<Vec<Entry>> = vec![Vec::new(); outsecs.len()];
        let image: &[u8] = out;
        // Each file's inputs are read in parallel; concatenating them in file
        // order keeps the serial walk's entry order, which ties depend on.
        let per_file = (par.iter(files).zip(placements).enumerate())
            .map(|(file, (obj, placed))| -> Result<FileEntries> {
                let (mut found, mut originals) = (Vec::new(), Vec::new());
                for (index, input) in obj.sections.iter().enumerate() {
                    let Some(table) = placed[index].out_sec.output_section().map(|o| o.index()) else { continue };
                    if input.sh_type != SHT_ARM_EXIDX || outsecs[table].flags & SHF_ALLOC == 0 {
                        continue;
                    }
                    let section = &outsecs[table];
                    let offset = placed[index].offset;
                    let removed = deleted.ranges(InputSectionId::from_usize_unchecked(file, index));
                    let size = (input.sh_size - removed.iter().map(|&(_, size)| u64::from(size)).sum::<u64>()) / 8 * 8;
                    let start = (section.offset + offset).get() as usize;
                    let entries = image
                        .get(start..start + size as usize)
                        .filter(|_| offset + size <= section.size)
                        .ok_or_else(|| bald_error::internal(".ARM.exidx input is outside its table"))?;
                    found.extend(entries.as_chunks::<8>().0.iter().enumerate().map(|(i, entry)| {
                        let at = section.addr + offset + i as u64 * 8;
                        let function = prel31(word(&entry[..4]), at);
                        let unwind = word(&entry[4..]);
                        let inline = unwind == EXIDX_CANTUNWIND || unwind & 0x8000_0000 != 0;
                        let extab = (!inline).then(|| prel31(unwind, at + 4));
                        if track {
                            originals.push((at, function, unwind, extab));
                        }
                        (table, (function, unwind, extab, true))
                    }));
                    // What layout deleted comes back from where its code went.
                    if !removed.is_empty() {
                        let restored = (placed.get(input.sh_link as usize))
                            .and_then(|code| Some(outsecs[code.out_sec.output_section()?.index()].addr + code.offset))
                            .and_then(|code| bald_arm_exidx_elide::entries(obj, index, removed, code))
                            .ok_or_else(|| bald_error::internal("deleted .ARM.exidx entry has no function"))?;
                        found.extend(
                            restored.into_iter().map(|(function, unwind)| (table, (function, unwind, None, true))),
                        );
                    }
                }
                Ok((found, originals))
            })
            .collect::<Result<Vec<_>>>()?;
        let mut originals = Vec::new();
        for (found, file_originals) in per_file {
            originals.extend(file_originals);
            for (table, entry) in found {
                tables[table].push(entry);
            }
        }
        let table_address = lld.then_some(outsecs[exidx].addr);
        tables[exidx].extend(
            uncovered(par, files, placements, outsecs, &FxHashMap::default(), (!folded.is_empty()).then_some(folded))
                .iter()
                .map(|&(output, offset)| (outsecs[output].addr + offset, EXIDX_CANTUNWIND, None, false))
                .chain((thunks.iter()).map(|&thunk| (thunk & !1, EXIDX_CANTUNWIND, None, true)))
                .filter(|&(function, ..)| table_address.is_none_or(|at| in_prel31(function, at))),
        );
        let text_end = text_end(outsecs, table_address);
        for (table, mut entries) in tables.into_iter().enumerate() {
            if entries.is_empty() && table != exidx {
                continue;
            }
            // Stable, so an input's own entry precedes a gap entry at the same
            // place.
            par.sort_by_key(&mut entries, |&(function, ..)| function);
            if table == exidx
                && let Some(end) = text_end
            {
                entries.push((end, EXIDX_CANTUNWIND, None, false));
            }
            // A zero-length function can end exactly where the next starts.
            // Its earlier unwind program must not describe the next function.
            // Keep reserved slots as identical zero-length coverage entries.
            let mut start = 0;
            while start < entries.len() {
                let end = start + entries[start..].iter().take_while(|e| e.0 == entries[start].0).count();
                let winner = entries[start..end].iter().rfind(|e| e.3).copied().unwrap_or(entries[end - 1]);
                entries[start..end].fill(winner);
                start = end;
            }
            let mut ranges: Vec<_> = spans.iter().filter(|s| s.0.index() == table).map(|s| (s.1, s.2)).collect();
            ranges.sort_unstable_by_key(|r| r.0);
            write_table(out, &outsecs[table], &ranges, entries, big, merge, track.then_some(&mut written))?;
        }
        written.sort_by_key(|e: &(u64, u64, u32, Option<u64>)| e.0);
        let mut offsets = Vec::with_capacity(originals.len() * 2);
        for (old, function, unwind, extab) in originals {
            let index = written.partition_point(|e| e.0 <= function);
            let entry = index.checked_sub(1).and_then(|i| written.get(i));
            offsets.push((old, entry.map(|e| e.1)));
            offsets.push((old + 4, entry.filter(|e| e.2 == unwind && e.3 == extab).map(|e| e.1 + 4)));
        }
        offsets.sort_unstable_by_key(|e| e.0);
        Ok(offsets)
    })
}

/// Write sorted entries only over the unwind inputs and their reservation;
/// other inputs and script data sharing the output retain their contents.
fn write_table(
    out: &mut [u8],
    section: &OutputSection,
    ranges: &[(u64, u64)],
    mut entries: Vec<(u64, u32, Option<u64>, bool)>,
    big: bool,
    merge: bool,
    mut written: Option<&mut Written>,
) -> Result<()> {
    let start = section.offset.get() as usize;
    let table = out
        .get_mut(start..start + section.size as usize)
        .ok_or_else(|| bald_error::internal(".ARM.exidx is outside the output"))?;
    let mut walk = Walk { last: None, merge };
    let mut described = false;
    let mut first = None;
    let mut kept = 0;
    let mut previous = None;
    for (index, entry) in entries.iter_mut().enumerate() {
        if entry.3 {
            first.get_or_insert((index, *entry));
        }
        described |= entry.3;
        // After coverage selection the ownership bit records a required entry.
        let unique = previous != Some(entry.0);
        previous = Some(entry.0);
        entry.3 = described && unique && walk.keeps(unwind_kind(entry.1, entry.2.is_some()));
        kept += usize::from(entry.3);
    }
    let slots =
        if ranges.is_empty() { table.len() / 8 } else { ranges.iter().map(|&(_, size)| size as usize / 8).sum() };
    if kept > slots {
        return Err(bald_error::internal(".ARM.exidx outgrew its reservation"));
    }
    if entries.len() < slots {
        return Err(bald_error::internal(".ARM.exidx reservation has no distinct coverage entries"));
    }
    let mut spare = slots - kept;
    // Prefer actual later coverage boundaries over repeating the first
    // descriptor at an unused leading slot. Keep those leading slots only
    // when the inputs' physical storage cannot otherwise be filled.
    let leading = first.map_or(0, |(index, _)| index);
    let mut leading_spare = spare.saturating_sub(entries.len() - leading - kept);
    let first = first.map(|(_, entry)| entry);
    let mut i = 0;
    let mut range = 0;
    let mut within = 0;
    for (function, unwind, extab, required) in entries {
        if first.is_some_and(|entry| function < entry.0) {
            if leading_spare == 0 {
                continue;
            }
            leading_spare -= 1;
        }
        // No unwind program precedes the first input/used thunk. Spare slots
        // there repeat that real descriptor, as GNU does for zero-length code.
        let (function, unwind, extab, _) =
            first.filter(|entry| !required && function < entry.0).unwrap_or((function, unwind, extab, required));
        if !required {
            if spare == 0 {
                continue;
            }
            spare -= 1;
        }
        let offset = if ranges.is_empty() {
            i * 8
        } else {
            while within >= ranges[range].1 as usize {
                within -= ranges[range].1 as usize;
                range += 1;
            }
            ranges[range].0 as usize + within
        };
        let at = section.addr + offset as u64;
        if !in_prel31(function, at) || extab.is_some_and(|address| !in_prel31(address, at + 4)) {
            anyhow::bail!(".ARM.exidx PREL31 entry at {at:#x} is out of range");
        }
        if let Some(written) = written.as_deref_mut() {
            written.push((function, at, unwind, extab));
        }
        let word0 = (function.wrapping_sub(at) as u32) & 0x7fff_ffff;
        let word1 = match extab {
            Some(extab) => (extab.wrapping_sub(at + 4) as u32) & 0x7fff_ffff,
            None => unwind,
        };
        let put = |v: u32| {
            if big { v.to_be_bytes() } else { v.to_le_bytes() }
        };
        table[offset..offset + 4].copy_from_slice(&put(word0));
        table[offset + 4..offset + 8].copy_from_slice(&put(word1));
        i += 1;
        within += 8;
    }
    Ok(())
}

/// Preserve exactly the unwind inputs' storage, including their added entries.
pub fn spans(
    files: &[FileRef],
    placements: &[&mut [Placement]],
    plans: &[ScriptSecPlan],
) -> Vec<(OutputSectionId, u64, u64)> {
    plans
        .iter()
        .flat_map(|plan| {
            plan.items.iter().filter_map(|item| {
                let ScriptItem::Input { section, advance, .. } = item else {
                    return None;
                };
                (files[section.file().index()].sections[section.section().index()].sh_type == SHT_ARM_EXIDX).then(
                    || (plan.out_sec, placements[section.file().index()][section.section().index()].offset, *advance),
                )
            })
        })
        .collect()
}

/// The address range the loader's PT_ARM_EXIDX names.
pub fn segment(outsecs: &[OutputSection]) -> Option<&OutputSection> {
    exidx_section(outsecs).map(|index| &outsecs[index])
}
