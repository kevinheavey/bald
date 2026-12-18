//! `.ARM.exidx` coverage in a relocatable (`-r`) link.
//!
//! The inputs' tables are concatenated in the order of their code, so the
//! last entry before code no input describes (an input section without a
//! table, or one whose first entry starts after its beginning) would cover
//! that code too once the object is linked. As GNU ld does (its unwind-rel
//! test, gold PR 19524), a CANTUNWIND entry goes in right after that entry,
//! relocated against the code's output section. None is needed before the
//! first described code or after a CANTUNWIND, and none ends the table:
//! the final link adds that.

use bald_arm_exidx::{arm, covers_start};
use bald_elf_arm::{EXIDX_CANTUNWIND, SHT_ARM_EXIDX};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;
use rustc_hash::FxHashMap;

/// An entry the link adds: after `.ARM.exidx` input `after` (file, section
/// index), in output section `table`, for code at `offset` in output
/// section `text`.
pub struct Gap {
    pub table: usize,
    pub after: (usize, usize),
    pub text: usize,
    pub offset: u64,
}

/// Whether the last entry of `.ARM.exidx` input `index` is a CANTUNWIND
/// (rather than a relocated reference to `.ARM.extab`).
fn ends_cantunwind(obj: &FileRef, index: usize) -> bool {
    let size = obj.sections[index].sh_size / 8 * 8;
    let Some(at) = size.checked_sub(4) else {
        return false;
    };
    let word = obj.section_bytes(index).ok().and_then(|bytes| bytes.get(at as usize..at as usize + 4)).map(|b| {
        let b = b.try_into().unwrap();
        if obj.big_endian { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }
    });
    word == Some(EXIDX_CANTUNWIND)
        && obj.relas_for(index).ok().is_none_or(|rows| rows.iter().all(|rela| rela.r_offset != at))
}

/// The entries a relocatable link adds, in no particular order.
pub fn gaps(files: &[FileRef], placements: &[&mut [Placement]], outsecs: &[OutputSection]) -> Vec<Gap> {
    if !arm(files) {
        return Vec::new();
    }
    // (code output, offset, file, section, its table and whether that
    // describes the section's start).
    let mut code = Vec::new();
    for (file, (obj, placements)) in files.iter().zip(placements).enumerate() {
        let mut tables = FxHashMap::default();
        for (index, section) in obj.sections.iter().enumerate() {
            let placed = placements.get(index).and_then(|p| p.out_sec.output_section());
            if section.sh_type == SHT_ARM_EXIDX
                && let Some(table) = placed
                && outsecs[table.index()].flags & SHF_ALLOC != 0
            {
                tables.entry(section.sh_link as usize).or_insert((index, table.index(), covers_start(obj, index)));
            }
        }
        for (index, placement) in placements.iter().enumerate() {
            let Some(output) = placement.out_sec.output_section().map(|o| o.index()) else {
                continue;
            };
            if outsecs[output].flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR
                && obj.sections[index].sh_type != SHT_ARM_EXIDX
                && obj.section_geometry(index).0 != 0
            {
                code.push((output, placement.offset, file, index, tables.get(&index).copied()));
            }
        }
    }
    code.sort_unstable_by_key(|&(output, offset, file, index, _)| (output, offset, file, index));
    let mut gaps = Vec::new();
    // The table input whose last entry describes code that runs on.
    let mut open: Option<(usize, (usize, usize), usize)> = None;
    for &(output, offset, file, _, table) in &code {
        if open.is_some_and(|(text, ..)| text != output) {
            open = None;
        }
        let starts = table.is_some_and(|(.., start)| start);
        if !starts && let Some((text, after, table)) = open.take() {
            gaps.push(Gap { table, after, text, offset });
        }
        if let Some((index, table, _)) = table
            && !ends_cantunwind(&files[file], index)
        {
            open = Some((output, (file, index), table));
        }
    }
    gaps
}

/// The end of `gap`'s preceding input, where its entry goes.
pub fn offset(files: &[FileRef], placements: &[&mut [Placement]], gap: &Gap) -> u64 {
    let (file, index) = gap.after;
    placements[file][index].offset + files[file].sections[index].sh_size / 8 * 8
}

/// Make room for the entries [`gaps`] finds: each table grows, and its
/// inputs after an added entry move up.
pub fn reserve(files: &[FileRef], placements: &mut [&mut [Placement]], outsecs: &mut [OutputSection]) {
    let gaps = gaps(files, placements, outsecs);
    if gaps.is_empty() {
        return;
    }
    let mut points: FxHashMap<usize, Vec<u64>> = FxHashMap::default();
    for gap in &gaps {
        points.entry(gap.table).or_default().push(offset(files, placements, gap));
    }
    for (&table, points) in &mut points {
        points.sort_unstable();
        outsecs[table].size += points.len() as u64 * 8;
    }
    for placements in placements.iter_mut() {
        // Index so the concurrent target scan never overlaps a mutable borrow of a row.
        for i in 0..placements.len() {
            if let Some(points) = placements[i].out_sec.output_section().and_then(|o| points.get(&o.index())) {
                let offset = placements[i].offset;
                placements[i].offset = offset + points.partition_point(|&point| point <= offset) as u64 * 8;
            }
        }
    }
}
