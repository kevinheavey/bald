//! Cold provenance for excluded definitions that resolution left unresolved.
use anyhow::Result;
use bald_elf_types::{SHF_EXCLUDE, SHT_NOBITS, STB_WEAK};
use bald_input_types::{FileId, FileRef, InputSymbolId, SymbolId};
use bald_resolve_types::{Definition, DynamicSource, RANK_STRONG, Resolution, merge_visibility};
use bald_script_sections::Sections;

#[derive(Default)]
pub(super) struct Definitions {
    missing: Vec<Option<InputSymbolId>>,
}
impl Definitions {
    pub(super) fn is_empty(&self) -> bool {
        self.missing.is_empty()
    }
}

// Full ranks are authoritative. Without them archive preparation already
// materialized LLD files in load_at/extraction order, including eager files.
fn before(files: &[FileRef<'_>], first: FileId, second: FileId) -> bool {
    let (a, b) = (files[first.index()].origin, files[second.index()].origin);
    if a.load_order() != 0 && b.load_order() != 0 { a.loaded_before(b) } else { first < second }
}

pub(super) fn unresolved_definitions(files: &[FileRef<'_>], resolution: &Resolution<'_>, lld: bool) -> Definitions {
    let mut candidates = Definitions::default();
    for (file, object) in files.iter().enumerate() {
        if !object.section_features.has_excluded(lld) {
            continue;
        }
        for (offset, symbol) in object.symbols[object.first_global..].iter().enumerate() {
            let index = object.first_global + offset;
            if symbol.binding() == STB_WEAK
                || !object
                    .sym_real_section(index)
                    .is_some_and(|section| object.sections[section.index()].sh_flags & SHF_EXCLUDE != 0)
            {
                continue;
            }
            let file = FileId::from_usize_unchecked(file);
            let global = resolution.file_globals[file.index()][offset].index();
            let earlier = lld
                && matches!(resolution.globals[global].def,
                Definition::Section(winner) if before(files, file, winner.file));
            if !earlier
                && !matches!(
                    resolution.globals[global].def,
                    Definition::WeakUndef | Definition::Dynamic { source: DynamicSource::UNRESOLVED, .. }
                )
            {
                continue;
            }
            if candidates.missing.is_empty() {
                candidates.missing.resize(resolution.globals.len(), None);
            }
            let slot = &mut candidates.missing[global];
            if slot.is_none_or(|old| before(files, file, old.file)) {
                *slot = Some(InputSymbolId::new(file, SymbolId::from_usize_unchecked(index)));
            }
        }
    }
    candidates
}

/// Restore only definitions actually named by surviving allocated relocations.
/// Real regular/DSO winners, unused exclusions and dead metadata stay unchanged.
pub(super) fn restore_referenced(
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    gone: &[Vec<bool>],
    script: Option<&Sections>,
    resolution: &mut Resolution<'_>,
    mut candidates: Definitions,
) -> Result<()> {
    if candidates.is_empty() {
        return Ok(());
    }
    for (file, object) in files.iter().enumerate() {
        let mut claims = super::claims_of(script, object);
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_type == SHT_NOBITS
                || super::reference_source(object, section, discarded[file].as_deref(), &gone[file], &mut claims)
                    .is_none()
            {
                continue;
            }
            for relocation in object.relas_for(section)? {
                if relocation.rtype() == 0 {
                    continue;
                }
                let Some(offset) = (relocation.sym() as usize).checked_sub(object.first_global) else {
                    continue;
                };
                if let Some(global) = resolution.file_globals[file].get(offset)
                    && let Some(definition) = candidates.missing.get_mut(global.index()).and_then(Option::take)
                {
                    let symbol = files[definition.file.index()].symbols[definition.sym.index()];
                    let global = &mut resolution.globals[global.index()];
                    global.def = Definition::Section(definition);
                    global.rank = RANK_STRONG;
                    global.visibility = merge_visibility(global.visibility, symbol.st_other & 3);
                }
            }
        }
    }
    Ok(())
}
