pub mod excluded;
pub mod filter;
pub mod preflight;
pub mod tls;
use anyhow::Result;
use bald_dynamic::SharedObject;
use bald_elf_types::{SHF_ALLOC, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE};
use bald_input_relocations::RelaTables;
use bald_input_types::{FileId, GlobalId, InputSectionId, ObjectFile, SectionId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, Placement, Placements, ScanTargets};
use bald_layout_types::ImportKind;
use bald_reloc_records::Relocations;
use bald_reloc_recovery_records::{DirectSite, DirectSites};
use bald_reloc_scan::{ScanContext, ScanResult};
use rustc_hash::FxHashSet;

type Scanner = fn(&bald_par::Par, &ScanContext<'_>, FileId, &ObjectFile<'_>, ScanTargets<'_>) -> Result<ScanResult>;

/// The ordinary demand scan remains untouched. Probe only ambiguous imported
/// direct references in the explicitly requested error-recovery route.
#[cold]
pub fn capture(
    par: &bald_par::Par,
    context: &ScanContext<'_>,
    dsos: &[SharedObject<'_>],
    demands: &[ScanResult],
    placements: &[ScanTargets<'_>],
    scan: Scanner,
) -> Result<Option<Box<DirectSites>>> {
    let resolution = context.inputs.common.resolution;
    let candidates: FxHashSet<GlobalId> = demands
        .iter()
        .flat_map(|file| &file.imports)
        .filter_map(|&(global, kind)| {
            if kind != ImportKind::Direct {
                return None;
            }
            let name = resolution.globals[global.index()].name();
            let base = &name[..name.iter().position(|&byte| byte == b'@').unwrap_or(name.len())];
            dsos.iter()
                .filter_map(|dso| dso.definition(name).or_else(|| dso.definition(base)))
                .any(|symbol| {
                    symbol.sym_type == STT_NOTYPE
                        || symbol.protected && matches!(symbol.sym_type, STT_FUNC | STT_GNU_IFUNC)
                })
                .then_some(global)
        })
        .collect();
    if candidates.is_empty() {
        return Ok(None);
    }
    let mut sites = Vec::new();
    for (file, object) in context.inputs.files.iter().enumerate() {
        if !demands[file]
            .imports
            .iter()
            .any(|(global, kind)| *kind == ImportKind::Direct && candidates.contains(global))
        {
            continue;
        }
        let placement = placements[file];
        // Each probe finds its section among dropped ones, which a scan passes over.
        let mut slots = vec![0; object.sections.len()];
        let mut alone = Placements::dropped(placement.indices().len());
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_flags & SHF_ALLOC == 0 || placement.get(section).unwrap() == DROPPED {
                continue;
            }
            slots[section] = 1;
            alone.set(section, Placement { out_sec: placement.get(section).unwrap(), offset: 0 });
            // The frame parser also reads other sections' placements.
            let target = if alone.target(section) == EH_FRAME_SEC { placement } else { ScanTargets::new(&alone) };
            for (index, relocation) in object.relas_for(section)?.into_iter().enumerate() {
                let symbol = relocation.sym() as usize;
                if symbol < object.first_global {
                    continue;
                }
                let Some(&global) = resolution.file_globals[file].get(symbol - object.first_global) else {
                    continue;
                };
                if !candidates.contains(&global) {
                    continue;
                }
                let mut probe = (**object).clone();
                let row = [relocation];
                let table = [Relocations::Full(&row)];
                probe.relas = RelaTables::probe(&slots, &table);
                probe.lazy_relas = &[];
                probe.alloc_rela_count = 1;
                let result = scan(par, context, FileId::from_usize_unchecked(file), &probe, target)?;
                if result.imports.iter().any(|&(target, kind)| target == global && kind == ImportKind::Direct) {
                    sites.push(DirectSite {
                        section: InputSectionId::new(
                            FileId::from_usize_unchecked(file),
                            SectionId::from_usize_unchecked(section),
                        ),
                        relocation: index,
                        global,
                    });
                }
            }
            slots[section] = 0;
            alone.set(section, Placement { out_sec: DROPPED, offset: 0 });
        }
    }
    Ok((!sites.is_empty()).then(|| Box::new(DirectSites::new(sites))))
}
