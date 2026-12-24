//! The `.ARM.exidx` input entries a link deletes before layout.
//!
//! GNU ld (`elf32_arm_fix_exidx_coverage`) deletes an input entry that says
//! what the one before it in text order says: a CANTUNWIND after a
//! CANTUNWIND, or under `--merge-exidx-entries` an inline description equal
//! to the previous one. It decides from the inputs and the order of their
//! code, before addresses are known, so the table is no larger than what
//! it keeps when layout places it, and a MEMORY region sized for that
//! holds it (LLD #60599). Bald decides the same way while reserving the
//! table, and deletes as many entries of each input as the walk drops from
//! it, the last ones it can, as relaxation deletes instruction bytes: the
//! copy skips them and their relocations, and the entries it keeps move
//! down with theirs.
//!
//! The final pass sorts and merges the table at its addresses afresh, and
//! a thunk placed later can make a dropped entry needed again, so it puts
//! every deleted entry back from what the input says: an entry is only
//! deleted when its function is a local symbol, or the section, of the
//! code section the input describes, plus an addend, and its description
//! is no reference to `.ARM.extab`.

pub mod reach;

use bald_elf_arm::{R_ARM_NONE, R_ARM_PREL31, SHT_ARM_EXIDX};
use bald_elf_types::STB_LOCAL;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement, PlacementTarget};
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_par::Par;
use rayon::prelude::*;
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

/// For each of `sections` (sorted indices) of `obj`, the end of the
/// furthest symbol defined in it: entries from there on can go without
/// moving or resizing a symbol.
fn symbol_reach(obj: &FileRef, sections: &[usize]) -> Vec<u64> {
    let mut reach = vec![0; sections.len()];
    for (symbol, sym) in obj.symbols.iter().enumerate().skip(1) {
        if let Some(section) = obj.sym_real_section(symbol)
            && let Ok(at) = sections.binary_search(&section.index())
        {
            reach[at] = reach[at].max(sym.st_value.saturating_add(sym.st_size));
        }
    }
    reach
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
/// `dropped` (file, section, entry) names in it that could be put back, the
/// last ones that can be, recording the ranges in `deletions`:
/// each input shrinks, later inputs move down and the table with its
/// script body shrinks. Nothing is deleted from a table holding anything
/// but unwind inputs, whose alignment the move could break, nor where a
/// symbol defined in the input reaches, so no symbol moves
/// ([`Deletions::try_insert_unreached`]). Returns how many entries it deleted.
pub fn remove(
    par: &Par,
    files: &[FileRef],
    placements: &mut [&mut [Placement]],
    (outsecs, plans): (&mut [OutputSection], &mut [ScriptSecPlan]),
    table: usize,
    dropped: Vec<(usize, usize, usize)>,
    deletions: &mut Deletions,
) -> u64 {
    if dropped.is_empty() {
        return 0;
    }
    remove_in(par, files, placements, (outsecs, plans), table, dropped, deletions)
}

fn remove_in(
    par: &Par,
    files: &[FileRef],
    placements: &mut [&mut [Placement]],
    (outsecs, plans): (&mut [OutputSection], &mut [ScriptSecPlan]),
    table: usize,
    mut dropped: Vec<(usize, usize, usize)>,
    deletions: &mut Deletions,
) -> u64 {
    let target = PlacementTarget::from(OutputSectionId::from_usize_unchecked(table));
    let foreign = (par.iter(&*placements).zip(files)).any(|(rows, obj)| {
        (rows.iter().zip(obj.sections.iter()))
            .any(|(placement, section)| placement.out_sec == target && section.sh_type != SHT_ARM_EXIDX)
    });
    if foreign {
        return 0;
    }
    par.sort_unstable(&mut dropped);
    let unreached: Vec<(InputSectionId, Vec<(u32, u32)>)> = par
        .into_iter(dropped.chunk_by(|a, b| a.0 == b.0).collect::<Vec<_>>())
        .flat_map_iter(|in_file| {
            let (file, obj) = (in_file[0].0, &files[in_file[0].0]);
            let runs: Vec<_> = in_file.chunk_by(|a, b| a.1 == b.1).collect();
            let sections: Vec<usize> = runs.iter().map(|run| run[0].1).collect();
            let reach = symbol_reach(obj, &sections);
            runs.into_iter().zip(sections).zip(reach).filter_map(move |((run, index), reach)| {
                let size = obj.sections[index].sh_size;
                if size % 8 != 0 || size > u64::from(u32::MAX) {
                    return None;
                }
                // Keep every entry a symbol reaches, so none moves.
                let reached = reach.div_ceil(8).min(size / 8) as usize;
                let deletable = deletable(obj, index);
                let dropped = run.iter().filter(|&&(.., entry)| deletable.get(entry).copied().unwrap_or(false)).count();
                let mut ranges: Vec<(u32, u32)> = Vec::new();
                for entry in (reached..deletable.len()).rev().filter(|&entry| deletable[entry]).take(dropped) {
                    let start = entry as u32 * 8;
                    match ranges.last_mut() {
                        Some(next) if next.0 == start + 8 => *next = (start, next.1 + 8),
                        _ => ranges.push((start, 8)),
                    }
                }
                ranges.reverse();
                (!ranges.is_empty()).then(|| (InputSectionId::from_usize_unchecked(file, index), ranges))
            })
        })
        .collect();
    let mut removed: FxHashMap<InputSectionId, u64> = FxHashMap::default();
    removed.reserve(unreached.len());
    // (offset, bytes removed before its end) per shrunk input, by offset.
    let mut cuts = Vec::with_capacity(unreached.len());
    deletions.reserve_unreached(unreached.len());
    for (section, ranges) in unreached {
        let size: u32 = ranges.iter().map(|&(_, size)| size).sum();
        if deletions.try_insert_unreached(section, ranges).is_none() {
            continue;
        }
        removed.insert(section, u64::from(size));
        cuts.push((placements[section.file().index()][section.section().index()].offset, u64::from(size)));
    }
    cuts.sort_unstable();
    let mut shift = 0;
    for cut in &mut cuts {
        shift += cut.1;
        cut.1 = shift;
    }
    // Every input after a shrunk one moves down by what went before it.
    par.iter_mut(placements).for_each(|rows| {
        // Index so the concurrent target scan never overlaps a mutable borrow of a row.
        for i in 0..rows.len() {
            if rows[i].out_sec == target {
                let offset = rows[i].offset;
                let before = cuts.partition_point(|&(cut, _)| cut < offset);
                rows[i].offset = offset - before.checked_sub(1).map_or(0, |cut| cuts[cut].1);
            }
        }
    });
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
