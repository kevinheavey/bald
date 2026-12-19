//! Imports named only from kept non-allocated sections under `--gc-sections`.
use bald_input_types::{FileRef, GlobalId};
use bald_layout_placement::Placement;
use bald_resolve_types::Resolution;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

/// The `candidates` (dynamic references no live allocated section makes)
/// that a relocation in a kept non-allocated section names, in `candidates`
/// order. Such a section is a GC root (SHF_GNU_RETAIN) in both modes, as in
/// LLD; GNU ld also walks every debug section it keeps, so with `debug` a
/// kept debug section counts too.
pub(crate) fn referenced(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    placements: &[&mut [Placement]],
    candidates: &[GlobalId],
    debug: bool,
) -> Vec<GlobalId> {
    let mut table = vec![0u8; resolution.globals.len()];
    for id in candidates {
        table[id.index()] = 1;
    }
    let found: Vec<GlobalId> = (par.iter(files).enumerate())
        .flat_map_iter(|(file, object)| {
            let table = &table;
            let globals: &[GlobalId] = resolution.file_globals.get(file).map_or(&[], |globals| globals);
            // Most files relocate no non-allocated section or name no
            // candidate (outside GNU's debug walk, no retained metadata):
            // rule them out before reading section headers or relocations.
            let possible = object.nonalloc_relocations
                && if debug { names_any(table, globals) } else { object.name_flags.gc_metadata() };
            let sections: Vec<usize> = (object.sec_class.iter().enumerate())
                .filter(|(_, class)| possible && class.named() && !class.alloc())
                .map(|(section, _)| section)
                .filter(|&section| {
                    let header = &object.sections[section];
                    (header.sh_flags & bald_elf_types::SHF_GNU_RETAIN != 0
                        || debug && bald_layout_bin_names::gnu_debugging_section(object.section_name(header)))
                        && placements[file].get(section).is_some_and(|p| p.out_sec.output_section().is_some())
                })
                .collect();
            let named = debug || !sections.is_empty() && names_any(table, globals);
            (sections.into_iter().filter(move |_| named)).flat_map(move |section| {
                let relocations = object.relas_for(section).ok().into_iter().flatten();
                relocations.filter_map(move |relocation| {
                    let symbol = (relocation.sym() as usize).checked_sub(object.first_global)?;
                    globals.get(symbol).copied().filter(|id| table[id.index()] != 0)
                })
            })
        })
        .collect();
    if found.is_empty() {
        return found;
    }
    for id in found {
        table[id.index()] = 2;
    }
    candidates.iter().copied().filter(|id| table[id.index()] == 2).collect()
}

/// Whether `globals` holds an id `table` marks, branch-free within chunks.
fn names_any(table: &[u8], globals: &[GlobalId]) -> bool {
    globals
        .chunks(32)
        .any(|chunk| chunk.iter().fold(0, |acc, id| acc | table.get(id.index()).copied().unwrap_or(0)) != 0)
}
