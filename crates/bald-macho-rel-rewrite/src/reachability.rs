use bald_macho_atom_lookup::AtomLookup;
use bald_macho_core::Arch;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_types::{
    ARM_NORMALIZED_SCATTERED, ARM64_RELOC_ADDEND, CPU_TYPE_ARM, RelocationInfo, S_ATTR_NO_DEAD_STRIP,
};
use bald_ragged_table::RaggedTable;
use rustc_hash::FxHashMap;
pub struct Reachability {
    pub dropped: RaggedTable<bool>,
    pub debug_aliases: FxHashMap<AtomId, bald_macho_rel_symbols::DebugAlias>,
    pub carved_records: FxHashMap<AtomId, Vec<bool>>,
    /// For each of `carved_records`, how many records before each are removed.
    removed_before: FxHashMap<AtomId, Vec<usize>>,
    /// Bytes in one compact-unwind record of this architecture.
    pub record: bald_macho_core::CompactUnwindRecord,
}
impl Reachability {
    pub fn kept_size(&self, objects: &[MachoObject], atom: AtomId) -> u64 {
        let object = atom.object().index();
        let section = atom.section().index();
        let input = &objects[object].sections[section];
        match self.carved_records.get(&atom) {
            Some(removed) => input.size - self.record.span(removed.iter().filter(|&&gone| gone).count()),
            None => input.size,
        }
    }
    pub fn carved_offset(&self, atom: AtomId, offset: u64) -> Option<u64> {
        let Some(removed) = self.carved_records.get(&atom) else {
            return Some(offset);
        };
        let record = self.record.index(offset);
        if removed.get(record) == Some(&true) {
            return None;
        }
        let before = &self.removed_before[&atom];
        Some(offset - self.record.span(before[record.min(removed.len())]))
    }
}
/// An ARM64_RELOC_ADDEND carries the next relocation's addend, not a target.
fn is_addend(arch: Arch, relocation: &RelocationInfo) -> bool {
    arch == Arch::Arm64 && relocation.r_type() == ARM64_RELOC_ADDEND
}
/// Whether `relocation` sits in a carved-out compact-unwind record.
fn in_removed_record(arch: Arch, removed: Option<&Vec<bool>>, relocation: &RelocationInfo) -> bool {
    let record = arch.compact_unwind_record();
    removed.is_some_and(|removed| removed.get(record.index(relocation.r_address as u64)) == Some(&true))
}
/// The atom of its own object that relocation `index` of `section` reaches
/// by place: by section ordinal, by an ARM scattered entry's input address
/// (a SECTDIFF, or the PAIR naming its subtrahend), or by naming a symbol
/// defined in the object, external ones only with `externals`. A reference
/// to an external name reaches whichever copy wins, perhaps not this one.
fn local_target(
    object: &AtomLookup<'_>,
    section: &bald_macho_input::MachoSection,
    index: usize,
    relocation: &RelocationInfo,
    externals: bool,
) -> Option<InputSectionId> {
    if relocation.is_extern() {
        let symbol_id = SymbolId::from_raw(relocation.symbolnum());
        let symbol = object.symbols.get(symbol_id.index())?;
        if !symbol.is_defined_sect() || (symbol.is_ext() && !externals) {
            return None;
        }
        return object.sym_sect.get(symbol_id.index()).copied();
    }
    if object.cputype == CPU_TYPE_ARM && relocation.symbolnum() & ARM_NORMALIZED_SCATTERED != 0 {
        return object.section_containing(u64::from(section.reloc_value(index) as u32));
    }
    InputSectionId::from_macho_ordinal(relocation.symbolnum())
}
pub fn plan(
    par: &bald_par::Par,
    objects: &mut [MachoObject],
    arch: Arch,
    demoted: &[InputSymbolId],
    debug_aliases: FxHashMap<AtomId, bald_macho_rel_symbols::DebugAlias>,
) -> Reachability {
    let mut dropped = initial_dropped(objects, demoted);
    let atoms: Vec<_> = objects.iter().map(AtomLookup::new).collect();
    let mut carved_records = carve_unwind_records(&atoms, arch, &dropped);
    while restore_referenced_atoms(&atoms, arch, &mut dropped, &carved_records, &debug_aliases) {
        carved_records = carve_unwind_records(&atoms, arch, &dropped);
    }
    if !demoted.is_empty() && dropped.iter().any(|row| row.contains(&true)) {
        bald_macho_eh_prune::prune_eh_frame(par, objects, |atom| {
            !dropped[atom.object().index()][atom.section().index()]
        });
    }
    // Pruning resized sections.
    let atoms: Vec<_> = objects.iter().map(AtomLookup::new).collect();
    drop_unreferenced_lsdas(&atoms, arch, &mut dropped, &carved_records);
    let removed_before = carved_records.iter().map(|(&atom, removed)| (atom, counts_before(removed))).collect();
    Reachability { debug_aliases, dropped, carved_records, removed_before, record: arch.compact_unwind_record() }
}
/// How many of `removed` are set before each index, its length included.
fn counts_before(removed: &[bool]) -> Vec<usize> {
    let mut count = 0;
    let after = removed.iter().map(|&gone| {
        count += usize::from(gone);
        count
    });
    std::iter::once(0).chain(after).collect()
}
fn initial_dropped(objects: &[MachoObject], demoted: &[InputSymbolId]) -> RaggedTable<bool> {
    // An atom is removable only when every definition on it lost the global merge. One surviving alias keeps the shared atom.
    let mut definitions = RaggedTable::filled(objects.iter().map(|object| object.sections.len()), 0u32);
    let mut lost = definitions.clone();
    for (object_index, object) in objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab()
                || !symbol.is_defined_sect()
                || (!symbol.is_ext() && matches!(object.sym_name(symbol).first(), Some(b'l' | b'L')))
            {
                continue;
            }
            if let Some(count) = object
                .sym_sect
                .get(symbol_index)
                .and_then(|&section| definitions[object_index].get_mut(section.index()))
            {
                *count += 1;
            }
        }
    }
    for &symbol_id in demoted {
        let object_index = symbol_id.object().index();
        let symbol_index = symbol_id.symbol().index();
        if let Some(count) = objects[object_index]
            .sym_sect
            .get(symbol_index)
            .and_then(|&section| lost[object_index].get_mut(section.index()))
        {
            *count += 1;
        }
    }
    // An object's `-faddrsig` table speaks for that object alone: one
    // without a usable table makes every symbol it touches significant. A
    // merged table would leave that object's symbols unlisted, so `--icf=safe`
    // could fold them; keep the tables only when every input has one.
    let tables = objects.iter().all(|object| {
        (object.sections.iter())
            .find(|section| section.is_addrsig())
            .is_some_and(|table| table.relocs.iter().all(|relocation| relocation.is_extern()))
    });
    RaggedTable::from_fn(objects.iter().map(|object| object.sections.len()), |object, section| {
        let definitions = definitions[object][section];
        (definitions > 0 && definitions == lost[object][section])
            || (!tables && objects[object].sections[section].is_addrsig())
    })
}

fn carve_unwind_records(
    objects: &[AtomLookup<'_>],
    arch: Arch,
    dropped: &RaggedTable<bool>,
) -> FxHashMap<AtomId, Vec<bool>> {
    let mut carved = FxHashMap::default();
    for (object_index, object) in objects.iter().enumerate() {
        for (section_index, section) in object.sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(object_index, section_index);
            if !section.is_section(bald_macho_types::SectionKind::CompactUnwind) || dropped[object_index][section_index]
            {
                continue;
            }
            let mut removed = vec![false; arch.compact_unwind_record().index(section.size)];
            let record = arch.compact_unwind_record().bytes();
            for (index, relocation) in section.relocs.iter().enumerate() {
                // ld64 -r names a global function by symbol: a losing weak
                // copy's record goes with it, while a personality named by
                // symbol leaves the record alone.
                let function = (relocation.r_address as u64).is_multiple_of(record);
                if is_addend(arch, relocation) || (relocation.is_extern() && !function) {
                    continue;
                }
                let Some(target) = local_target(object, section, index, relocation, true) else {
                    continue;
                };
                if dropped[object_index].get(target.index()) != Some(&true) {
                    continue;
                }
                let record = arch.compact_unwind_record().index(relocation.r_address as u64);
                if let Some(slot) = removed.get_mut(record) {
                    *slot = true;
                }
            }
            if removed.contains(&true) {
                carved.insert(atom, removed);
            }
        }
    }
    carved
}

fn restore_referenced_atoms(
    objects: &[AtomLookup<'_>],
    arch: Arch,
    dropped: &mut RaggedTable<bool>,
    carved: &FxHashMap<AtomId, Vec<bool>>,
    debug_aliases: &FxHashMap<AtomId, bald_macho_rel_symbols::DebugAlias>,
) -> bool {
    let mut changed = false;
    for (object_index, object) in objects.iter().enumerate() {
        for (section_index, section) in object.sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(object_index, section_index);
            if dropped[object_index][section_index] {
                continue;
            }
            if section.is_section(bald_macho_types::SectionKind::EhFrame) {
                continue; // A frame describes code; it must not resurrect a losing weak definition.
            }
            let removed = carved.get(&atom);
            for (index, relocation) in section.relocs.iter().enumerate() {
                if is_addend(arch, relocation) || in_removed_record(arch, removed, relocation) {
                    continue;
                }
                // A local label (an `l` one too) names this very body.
                let Some(target) = local_target(object, section, index, relocation, false) else {
                    continue;
                };
                // Debug metadata describes the coalesced definition; it must
                // not resurrect its discarded weak body. Unsplittable inputs
                // without a unique representative retain the conservative path.
                if section.in_segment(bald_macho_types::Segment::Dwarf)
                    && debug_aliases.contains_key(&AtomId::from_indices_unchecked(object_index, target.index()))
                {
                    continue;
                }
                if dropped[object_index].get(target.index()) == Some(&true) {
                    dropped[object_index][target.index()] = false;
                    changed = true;
                }
            }
        }
    }
    changed
}

fn drop_unreferenced_lsdas(
    objects: &[AtomLookup<'_>],
    arch: Arch,
    dropped: &mut RaggedTable<bool>,
    carved: &FxHashMap<AtomId, Vec<bool>>,
) {
    let mut referenced = RaggedTable::filled(objects.iter().map(|object| object.sections.len()), false);
    for (object_index, object) in objects.iter().enumerate() {
        for (section_index, section) in object.sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(object_index, section_index);
            if dropped[object_index][section_index] {
                continue;
            }
            let removed = carved.get(&atom);
            for (index, relocation) in section.relocs.iter().enumerate() {
                if is_addend(arch, relocation) || in_removed_record(arch, removed, relocation) {
                    continue;
                }
                let target = local_target(object, section, index, relocation, true);
                if let Some(referenced) = target.and_then(|target| referenced[object_index].get_mut(target.index())) {
                    *referenced = true;
                }
            }
        }
    }

    for (object_index, object) in objects.iter().enumerate() {
        let mut exported = None;
        for (section_index, section) in object.sections.iter().enumerate() {
            if section.sectname != "__gcc_except_tab"
                || dropped[object_index][section_index]
                || referenced[object_index][section_index]
                || section.flags & S_ATTR_NO_DEAD_STRIP != 0
            {
                continue;
            }
            // The sections holding an external definition.
            let exported = exported.get_or_insert_with(|| {
                let mut exported = vec![false; object.sections.len()];
                for (symbol, section) in object.symbols.iter().zip(&object.sym_sect) {
                    if !symbol.is_stab()
                        && symbol.is_ext()
                        && symbol.is_defined_sect()
                        && let Some(exported) = exported.get_mut(section.index())
                    {
                        *exported = true;
                    }
                }
                exported
            });
            if !exported[section_index] {
                dropped[object_index][section_index] = true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_before_every_index() {
        let removed = [true, false, true, true, false];
        let counts = counts_before(&removed);
        for index in 0..=removed.len() {
            assert_eq!(counts[index], removed[..index].iter().filter(|&&gone| gone).count());
        }
        assert_eq!(counts.len(), removed.len() + 1);
    }
}
