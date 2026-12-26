//! Absolute relocation sites in sections that load nothing.
use anyhow::Result;
use bald_elf_types::{Arch, SHT_NOBITS};
use bald_input_types::{FileId, FileRef, InputSymbolId, SymbolId};
use bald_reloc_scan::ScanResult;
use bald_resolve_types::Resolution;
use bald_script_sections::Sections;

/// Drop the absolute relocation sites `result` found in sections that load
/// nothing (`SHT_NOBITS`, or whose relocations a script discards), except
/// those a packed relative relocation still needs: under
/// `pack_relative_relocs`, the base-relative ones no IFUNC resolver names.
pub fn filter_sites(
    result: &mut ScanResult,
    script: Option<&Sections>,
    files: &[FileRef],
    resolution: &Resolution,
    (flags, ifunc_exports): (&[u8], &[InputSymbolId]),
    file: FileId,
    (arch, pack_relative_relocs): (Arch, bool),
) -> Result<()> {
    let object = files[file.index()];
    let mut last = None;
    let mut written = 0;
    for index in 0..result.absolute_sites.len() {
        let site = result.absolute_sites[index];
        let section = site.section().index();
        if last.is_none_or(|(previous, _)| previous != section) {
            let header = &object.sections[section];
            last = Some((
                section,
                header.sh_type == SHT_NOBITS
                    || script.is_some_and(|script| {
                        bald_layout_script_flags::input_relocations_discarded(
                            script,
                            object.origin.source(object.name),
                            object.section_name(header),
                            header.sh_flags,
                        )
                    }),
            ));
        }
        let mut retain = !last.unwrap().1;
        if !retain && pack_relative_relocs {
            let relocation = &object.relas_for(section)?.at(site.relocation().index());
            let resolver = arch.is_arm()
                && relocation.r_addend == 0
                && !ifunc_exports.is_empty()
                && names_resolver(files, resolution, (flags, ifunc_exports), file, relocation.sym());
            retain = !resolver
                && bald_reloc::base_relative_site(
                    object,
                    resolution,
                    (flags, None),
                    InputSymbolId::new(file, SymbolId::from_u32(relocation.sym())),
                    arch,
                    (relocation.rtype(), relocation.r_addend),
                );
        }
        if retain {
            result.absolute_sites[written] = site;
            written += 1;
        }
    }
    result.absolute_sites.truncate(written);
    Ok(())
}

/// Whether symbol `sym` of `file` is an IFUNC of this image whose resolver has a name in `ifunc_exports`.
#[inline]
fn names_resolver(
    files: &[FileRef],
    resolution: &Resolution,
    (flags, ifunc_exports): (&[u8], &[InputSymbolId]),
    file: FileId,
    sym: u32,
) -> bool {
    let object = files[file.index()];
    let target = InputSymbolId::new(file, SymbolId::from_u32(sym));
    let origin = if target.sym.index() < object.first_global {
        let sym = &object.symbols[target.sym.index()];
        (sym.sym_type() == bald_elf_types::STT_GNU_IFUNC && !sym.is_undef()).then_some(target)
    } else {
        let id = resolution.file_globals[file.index()][target.sym.index() - object.first_global];
        let local = bald_reloc_scan::GF_IFUNC | bald_reloc_scan::GF_BASE_REL;
        if flags[id.index()] & (local | bald_reloc_scan::GF_INTERPOSABLE) != local {
            None
        } else {
            resolution.globals[id.index()].def.section()
        }
    };
    let identity = |origin: InputSymbolId| {
        let obj = files[origin.file.index()];
        (origin.file, obj.sym_real_section(origin.sym.index()), obj.symbols[origin.sym.index()].st_value)
    };
    origin.is_some_and(|origin| ifunc_exports.iter().any(|&export| identity(export) == identity(origin)))
}
