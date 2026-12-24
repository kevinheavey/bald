//! Explicit dynamic-reference and export-list GC roots.
use bald_elf_types::STT_OBJECT;
use bald_gc_state::exported_section;
use bald_input_types::{FileRef, GlobalId, InputSectionId};
use bald_resolve_types::{Definition, Resolution};
use bald_version_script::VersionScript;
use rayon::prelude::*;
/// Executables export default/protected names referenced or defined by input DSOs,
/// as GNU ld, lld and mold do, even without input relocations to their sections.
pub fn dynamic_reference_roots(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    globals: &[Option<GlobalId>],
) -> Vec<InputSectionId> {
    par.iter(globals).filter_map(|&global| exported_section(files, &resolution.globals[global?.index()])).collect()
}

/// Explicit dynamic-list matches are roots. Only LLD also roots implicit data exports.
pub fn dynamic_list_roots(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    list: &bald_version_script::DynamicList,
    lld: bool,
) -> Vec<InputSectionId> {
    par.iter(&resolution.globals)
        .filter_map(|g| {
            let section = exported_section(files, g)?;
            let Definition::Section(r) = g.def else {
                return None;
            };
            let is_data = files[r.file.index()].symbols[r.sym.index()].sym_type() == STT_OBJECT;
            list.matches(g.name(), lld && is_data).then_some(section)
        })
        .collect()
}

/// Exported default/protected definitions are shared-library roots, even without
/// input references. Hidden/internal and version-localized names use reachability.
pub fn exported_section_roots(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    version_script: Option<&VersionScript>,
) -> Vec<InputSectionId> {
    par.iter(&resolution.globals)
        .enumerate()
        .filter_map(|(index, g)| {
            let section = exported_section(files, g)?;
            let hidden = |script: &VersionScript| script.classify_global::<true>(&resolution.globals, index).is_none();
            (!version_script.is_some_and(hidden)).then_some(section)
        })
        .collect()
}
