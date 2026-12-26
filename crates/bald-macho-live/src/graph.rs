use bald_macho_atom_lookup::AtomLookup;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_read::pairs::paired_relocations;
use bald_macho_types::{ARM_NORMALIZED_SCATTERED, CPU_TYPE_ARM, CPU_TYPE_X86_64, RelocationInfo};
use bald_ragged_table::RaggedTable;

use crate::unwind;
use bald_macho_live_definitions::Definitions;

/// The definitions reachability has not asked for yet. Each name's atoms
/// join the first dependency list that names it, from whichever thread; a
/// later reference adds nothing, as the atoms are already on their way.
/// With no `taken` list, every name yields its atoms and none is consumed:
/// a probe of an atom's references that leaves reachability unchanged.
pub struct Taken<'a> {
    pub definitions: &'a Definitions,
    pub taken: Option<&'a [std::sync::atomic::AtomicBool]>,
}

impl Taken<'_> {
    pub fn take_into(&self, name: NameId, dependencies: &mut Vec<AtomId>) {
        use std::sync::atomic::Ordering::Relaxed;
        // As with atoms, a name already taken is only read.
        let first = self.taken.is_none_or(|taken| {
            taken.get(name.index()).is_some_and(|taken| !taken.load(Relaxed) && !taken.swap(true, Relaxed))
        });
        if first && let Some(atoms) = self.definitions.get(name) {
            dependencies.extend_from_slice(atoms);
        }
    }
}

type Edges = RaggedTable<Vec<AtomId>>;

pub fn unwind_edges(par: &bald_par::Par, objects: &[MachoObject]) -> crate::UnwindEdges {
    use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
    let lengths = || objects.iter().map(|object| object.sections.len());
    let empty = par.into_iter(0..lengths().sum::<usize>()).with_min_len(1 << 14).map(|_| Vec::new()).collect();
    let mut edges: Edges = RaggedTable::from_entries(lengths(), empty);
    let named = unwind::add_edges(par, objects, &mut edges);
    crate::UnwindEdges { local: edges, named }
}

/// Called once per reached atom. Named definition lists are consumed only
/// here: every target is then marked live, so later references to the same
/// name need not copy or walk that list again. Unreached atoms consume nothing.
pub fn add_dependencies(
    objects: &[AtomLookup<'_>],
    source: AtomId,
    definitions: &Taken<'_>,
    object_names: &ObjectNames,
    dependencies: &mut Vec<AtomId>,
) {
    let object = &objects[source.object().index()];
    let section = &object.sections[source.section().index()];
    // Per atom: compare the two names directly rather than classify.
    if section.is_section(bald_macho_types::SectionKind::EhFrame) {
        // The table remains available for emission, but only live FDEs
        // reach its personality and LSDA references (see unwind edges).
    } else if section.is_section(bald_macho_types::SectionKind::CompactUnwind) {
        add_compact_unwind_dependencies(object, source.object(), definitions, object_names, section, dependencies)
    } else {
        add_section_dependencies(object, source.object(), definitions, object_names, section, dependencies)
    }
}

fn add_compact_unwind_dependencies(
    object: &MachoObject,
    object_id: ObjectId,
    definitions: &Taken<'_>,
    object_names: &ObjectNames,
    section: &MachoSection,
    dependencies: &mut Vec<AtomId>,
) {
    for reloc in &section.relocs {
        // Local metadata follows its function through unwind edges; rooting
        // it from the table would retain dead functions' LSDAs/personalities.
        if !(reloc.r_address as u64).is_multiple_of(32)
            && reloc.is_extern()
            && object.symbols.get(reloc.symbolnum() as usize).is_some_and(|s| s.is_ext())
        {
            add_named_target(object, object_id, definitions, object_names, reloc, dependencies);
        }
    }
}

fn add_section_dependencies(
    object: &AtomLookup<'_>,
    object_index: ObjectId,
    definitions: &Taken<'_>,
    object_names: &ObjectNames,
    source: &MachoSection,
    dependencies: &mut Vec<AtomId>,
) {
    let arm64 = object.cputype != CPU_TYPE_X86_64;
    // ARM64_RELOC_ADDEND is no relocation of its own: it carries the next
    // entry's addend in the field a section-based relocation uses for its
    // section, and must not be read as a section ordinal.
    for paired in paired_relocations(&source.relocs, object.cputype) {
        let (index, reloc) = (paired.index, &paired.reloc);
        let offset = paired.addend();
        if reloc.is_extern() {
            let symbol_id = SymbolId::from_raw(reloc.symbolnum());
            let Some(symbol) = object.symbols.get(symbol_id.index()) else {
                continue;
            };
            // A weak external resolves to the chosen copy, perhaps another
            // object's, which the name lookup below reaches.
            if symbol.is_defined_sect()
                && !(symbol.is_ext() && symbol.is_weak_def())
                && let Some(&section) = object.sym_sect.get(symbol_id.index())
                && section.index() < object.sections.len()
            {
                dependencies.push(AtomId::new(object_index, section));
                if (offset != 0 || bald_macho_reloc_target::liveness::has_implicit_addend(arm64, reloc.r_type()))
                    && !(symbol.is_ext() && object.cputype == CPU_TYPE_X86_64)
                    && let Some(target) =
                        bald_macho_reloc_target::liveness::additional_target(object, source, index, offset)
                {
                    dependencies.push(AtomId::new(object_index, target));
                }
            }
            if symbol.is_ext() {
                let name = object_names.get(InputSymbolId::new(object_index, symbol_id));
                definitions.take_into(name, dependencies);
            }
        } else if object.cputype == CPU_TYPE_ARM && reloc.symbolnum() & ARM_NORMALIZED_SCATTERED != 0 {
            // A scattered ARM entry (a SECTDIFF, or the PAIR naming its
            // subtrahend) carries its target's input address, not a section.
            if let Some(section_id) = object.section_containing(u64::from(source.reloc_value(index) as u32)) {
                dependencies.push(AtomId::new(object_index, section_id));
                // A C string label plus an offset reaches a later string.
                let piece = &object.sections[section_id.index()];
                if piece.sect_type() == bald_macho_types::S_CSTRING_LITERALS
                    && let Some(to) = bald_macho_reloc_target::liveness::arm_scattered_target(object, source, index)
                    && let Some(section_id) = bald_macho_reloc_target::liveness::crossed_cstring(object, piece, to)
                {
                    dependencies.push(AtomId::new(object_index, section_id));
                }
            }
        } else if let Some(section_id) = InputSectionId::from_macho_ordinal(reloc.symbolnum())
            && section_id.index() < object.sections.len()
        {
            dependencies.push(AtomId::new(object_index, section_id));
        }
    }
}

pub(crate) fn add_named_target(
    object: &MachoObject,
    object_id: ObjectId,
    definitions: &Taken<'_>,
    object_names: &ObjectNames,
    reloc: &RelocationInfo,
    dependencies: &mut Vec<AtomId>,
) {
    if !reloc.is_extern() {
        if let Some(section) = InputSectionId::from_macho_ordinal(reloc.symbolnum()) {
            dependencies.push(AtomId::new(object_id, section));
        }
        return;
    }
    let symbol_id = SymbolId::from_raw(reloc.symbolnum());
    let Some(symbol) = object.symbols.get(symbol_id.index()) else {
        return;
    };
    if !symbol.is_ext() {
        if symbol.is_defined_sect() {
            dependencies.push(AtomId::new(object_id, object.sym_sect[symbol_id.index()]));
        }
        return;
    }
    let name = object_names.get(InputSymbolId::new(object_id, symbol_id));
    definitions.take_into(name, dependencies);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_gives_its_definition_once() {
        let mut names = bald_macho_names::NameTable::with_capacity(4);
        let [empty, strong, weak, missing] = [b"a", b"b", b"c", b"d"].map(|s| names.intern_unchecked(s));
        let [a, b, c] = [(0, 1), (1, 0), (2, 0)].map(|(o, s)| AtomId::from_indices_unchecked(o, s));
        let definitions = Definitions::from_selected(vec![None, Some((a, false)), Some((c, true))]);
        let taken: Vec<_> = (0..3).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
        let taker = Taken { definitions: &definitions, taken: Some(&taken) };
        let mut dependencies = vec![b];
        for name in [empty, strong, strong, weak, weak, missing] {
            taker.take_into(name, &mut dependencies);
        }
        assert_eq!(dependencies, [b, a, c]);
        assert!(taken.iter().all(|taken| taken.load(std::sync::atomic::Ordering::Relaxed)));
    }
}
