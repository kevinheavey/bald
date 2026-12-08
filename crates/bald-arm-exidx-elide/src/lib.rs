//! The `.ARM.exidx` input entries a link deletes before layout.
//!
//! GNU ld (`elf32_arm_fix_exidx_coverage`) deletes an input entry that says
//! what the one before it in text order says: a CANTUNWIND after a
//! CANTUNWIND, or under `--merge-exidx-entries` an inline description equal
//! to the previous one. It decides from the inputs and the order of their
//! code, before addresses are known, so the table is no larger than what
//! it keeps when layout places it, and a MEMORY region sized for that
//! holds it (LLD #60599). Bald decides the same way while reserving the
//! table, and deletes as many entries from the end of each input as the
//! walk drops from it, as relaxation deletes instruction bytes: the copy
//! skips them and their relocations, and the entries it keeps stay where
//! their relocations say.
//!
//! The final pass sorts and merges the table at its addresses afresh, and
//! a thunk placed later can make a dropped entry needed again, so it puts
//! every deleted entry back from what the input says: an entry is only
//! deleted when its function is a local symbol, or the section, of the
//! code section the input describes, plus an addend, and its description
//! is no reference to `.ARM.extab`.

use bald_elf_arm::{R_ARM_NONE, R_ARM_PREL31, SHT_ARM_EXIDX};
use bald_elf_types::STB_LOCAL;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{Deletions, Placement, SectionDels};
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use rustc_hash::FxHashMap;

/// Per entry of `.ARM.exidx` input `index`, the (symbol, addend) of the
/// PREL31 naming its function when the link may delete the entry: that
/// relocation names it by a local symbol of the code the input describes,
/// and the entry's other relocations are R_ARM_NONE markers.
fn functions(obj: &FileRef, index: usize) -> Vec<Option<(usize, i64)>> {
    let code = obj.sections[index].sh_link as usize;
    let count = (obj.sections[index].sh_size / 8) as usize;
    let mut functions = vec![None; count];
    let mut blocked = vec![false; count];
    for rela in obj.relas_for(index).into_iter().flat_map(|rows| rows.iter()) {
        let entry = usize::try_from(rela.r_offset / 8).unwrap_or(usize::MAX);
        let (Some(function), Some(blocked)) = (functions.get_mut(entry), blocked.get_mut(entry)) else {
            continue;
        };
        let symbol = rela.sym() as usize;
        if rela.r_offset % 8 == 0
            && rela.rtype() == R_ARM_PREL31
            && function.is_none()
            && obj.symbols.get(symbol).is_some_and(|sym| sym.binding() == STB_LOCAL)
            && obj.sym_real_section(symbol).is_some_and(|section| section.index() == code)
        {
            *function = Some((symbol, rela.r_addend));
        } else if rela.rtype() != R_ARM_NONE {
            *blocked = true;
        }
    }
    functions.into_iter().zip(blocked).map(|(function, blocked)| function.filter(|_| !blocked)).collect()
}

/// Which entries of `.ARM.exidx` input `index` the link may delete.
pub fn deletable(obj: &FileRef, index: usize) -> Vec<bool> {
    functions(obj, index).into_iter().map(|function| function.is_some()).collect()
}

/// The entries `deleted` (sorted input offsets and sizes) of `.ARM.exidx`
/// input `index` as the table holds them: the address of each function,
/// as R_ARM_PREL31 computes it with the code at `code`, and its
/// description. None if one cannot be deleted.
pub fn entries(obj: &FileRef, index: usize, deleted: &[(u32, u32)], code: u64) -> Option<Vec<(u64, u32)>> {
    let functions = functions(obj, index);
    let bytes = obj.section_bytes(index).ok()?;
    let entries = deleted.iter().flat_map(|&(start, size)| start as usize / 8..(start + size) as usize / 8);
    entries
        .map(|entry| {
            let (symbol, addend) = (*functions.get(entry)?)?;
            let value = obj.symbols[symbol].st_value;
            // A Thumb symbol's low bit is its state: the addend cannot clear it.
            let addend = if value & 1 != 0 { addend & !1 } else { addend };
            let word: [u8; 4] = bytes.get(entry * 8 + 4..entry * 8 + 8)?.try_into().ok()?;
            let word = if obj.big_endian { u32::from_be_bytes(word) } else { u32::from_le_bytes(word) };
            Some((code.wrapping_add(value).wrapping_add_signed(addend), word))
        })
        .collect()
}

/// Delete, from each input in output section `table`, as many entries as
/// `dropped` (file, section, entry) names in it, from its end while they
/// can be put back, recording the ranges in `deletions`: each input
/// shrinks, later inputs move down and the table with its script body
/// shrinks. Nothing is deleted from a table holding anything but unwind
/// inputs, whose alignment the move could break. Returns how many entries
/// it deleted.
pub fn remove(
    files: &[FileRef],
    placements: &mut [&mut [Placement]],
    (outsecs, plans): (&mut [OutputSection], &mut [ScriptSecPlan]),
    table: usize,
    mut dropped: Vec<(usize, usize, usize)>,
    deletions: &mut Deletions,
) -> u64 {
    if dropped.is_empty() {
        return 0;
    }
    let mut members = Vec::new();
    for (file, rows) in placements.iter().enumerate() {
        for (index, placement) in rows.iter().enumerate() {
            if placement.out_sec.output_section().is_some_and(|output| output.index() == table) {
                if files[file].sections[index].sh_type != SHT_ARM_EXIDX {
                    return 0;
                }
                members.push((placement.offset, file, index));
            }
        }
    }
    dropped.sort_unstable();
    let mut removed: FxHashMap<InputSectionId, u64> = FxHashMap::default();
    for run in dropped.chunk_by(|a, b| (a.0, a.1) == (b.0, b.1)) {
        let (file, index) = (run[0].0, run[0].1);
        let deletable = deletable(&files[file], index);
        let tail = deletable.iter().rev().take_while(|&&deletable| deletable).count().min(run.len());
        if tail != 0 {
            let section = InputSectionId::from_usize_unchecked(file, index);
            removed.insert(section, tail as u64 * 8);
            deletions.insert(section, SectionDels::new(vec![((deletable.len() - tail) as u32 * 8, tail as u32 * 8)]));
        }
    }
    members.sort_unstable();
    let mut shift = 0;
    for (_, file, index) in members {
        placements[file][index].offset -= shift;
        shift += removed.get(&InputSectionId::from_usize_unchecked(file, index)).copied().unwrap_or(0);
    }
    outsecs[table].size -= shift;
    let deleted = shift / 8;
    for plan in plans.iter_mut().filter(|plan| plan.out_sec.index() == table) {
        for item in &mut plan.items {
            if let ScriptItem::Input { section, advance, .. } = item
                && let Some(bytes) = removed.get(section)
            {
                *advance -= bytes;
            }
        }
    }
    deleted
}
