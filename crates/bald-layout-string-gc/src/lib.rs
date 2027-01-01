#![forbid(unsafe_code)]
//! Which entries of the allocated mergeable sections the rest of a link
//! uses. `--gc-sections` keeps or drops an input section whole, so one string
//! of a `.rodata.str1.1` in use keeps those that only dropped functions used.
//! LLD collects each entry by itself, and so does a link for a device whose
//! memory a script limits (see `clanker-docs/output-order-policy.md`). This
//! reads every live relocation again, which a large hosted link should not.

use anyhow::Result;
use bald_elf_types::{SHF_ALLOC, SHF_GNU_RETAIN, SHF_MERGE, STT_SECTION, is_c_identifier};
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, ObjectFile, SymbolId};
use bald_layout_placement::{DROPPED, Placement};
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// The offsets that the link uses in mergeable sections, ascending.
#[derive(Default)]
pub struct Used(Vec<(InputSectionId, u64)>);

impl Used {
    /// The offsets in use in `section`. A section with none stays whole:
    /// something other than a reference to its entries keeps it.
    pub fn of(&self, section: InputSectionId) -> &[(InputSectionId, u64)] {
        let start = self.0.partition_point(|&(other, _)| other < section);
        let rest = &self.0[start..];
        &rest[..rest.partition_point(|&(other, _)| other == section)]
    }
}

pub fn used(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    placements: &[&mut [Placement]],
    script: &bald_script_sections::Sections,
) -> Result<Used> {
    let placements: Vec<&[Placement]> = placements.iter().map(|rows| &**rows).collect();
    let marked: Vec<Vec<_>> = par
        .iter(files)
        .enumerate()
        .map(|(file, &obj)| mark_file(files, resolution, &placements, FileId::from_usize_unchecked(file), obj))
        .collect::<Result<_>>()?;
    // A script's KEEP names whole sections. (LLD keeps only the first entry.)
    let kept: FxHashSet<InputSectionId> =
        bald_gc_section_scan::script_kept(par, files, script, |header| header.sh_flags & SHF_MERGE != 0)
            .into_iter()
            .collect();
    let mut used = marked.concat();
    used.retain(|(section, _)| !kept.contains(section));
    used.sort_unstable();
    used.dedup();
    Ok(Used(used))
}

fn mark_file(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    placements: &[&[Placement]],
    file: FileId,
    obj: &ObjectFile<'_>,
) -> Result<Vec<(InputSectionId, u64)>> {
    let mut used = Vec::new();
    let live = |section: usize| {
        placements[file.index()].get(section).is_some_and(|placement| placement.out_sec != DROPPED)
            && obj.sections[section].sh_flags & SHF_ALLOC != 0
    };
    for section in (0..obj.sections.len()).filter(|&section| live(section)) {
        if obj.relocation_count(section) == 0 {
            continue;
        }
        for rela in obj.relas_for(section)?.iter() {
            used.extend(target(files, resolution, file, obj, rela.sym(), rela.r_addend));
        }
    }
    // Scripts, the command line and the symbol tables can name these.
    for (index, symbol) in obj.symbols.iter().enumerate() {
        // Not the temporaries, nor the marks of code and data.
        let named = || !matches!(obj.sym_name(symbol), [] | [b'$', ..] | [b'.', b'L', ..]);
        if symbol.sym_type() != STT_SECTION && (index >= obj.first_global || named()) {
            used.extend(entry(files, InputSymbolId::new(file, SymbolId::from_usize_unchecked(index)), 0));
        }
    }
    Ok(used)
}

/// The place in a mergeable section that a relocation names, if it does.
fn target(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    file: FileId,
    obj: &ObjectFile<'_>,
    symbol: u32,
    addend: i64,
) -> Option<(InputSectionId, u64)> {
    let index = symbol as usize;
    let definition = if index < obj.first_global {
        (index < obj.symbols.len()).then(|| InputSymbolId::new(file, SymbolId::from_u32(symbol)))?
    } else {
        let global = resolution.file_globals[file.index()].get(index - obj.first_global)?;
        let Definition::Section(definition) = resolution.globals[global.index()].def else {
            return None;
        };
        definition
    };
    entry(files, definition, addend)
}

/// An entry is named as the output's relocations find it: a section symbol by
/// the sum with the addend, any other symbol by its value, whatever is added.
fn entry(files: &[FileRef<'_>], symbol: InputSymbolId, addend: i64) -> Option<(InputSectionId, u64)> {
    let (file, obj) = (symbol.file, files[symbol.file.index()]);
    let section = obj.sym_real_section(symbol.sym.index())?;
    let header = obj.sections.get(section.index())?;
    if header.sh_flags & (SHF_ALLOC | SHF_MERGE) != SHF_ALLOC | SHF_MERGE
        // Kept for itself, or for its `__start_` and `__stop_` symbols.
        || header.sh_flags & SHF_GNU_RETAIN != 0
        || is_c_identifier(obj.section_name(header))
    {
        return None;
    }
    let symbol = &obj.symbols[symbol.sym.index()];
    let addend = if symbol.sym_type() == STT_SECTION { addend } else { 0 };
    Some((InputSectionId::new(file, section), symbol.st_value.wrapping_add_signed(addend)))
}
