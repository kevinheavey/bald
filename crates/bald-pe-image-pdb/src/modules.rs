//! The PDB's modules, which need no more of the image than its addresses:
//! they can be built while the image is.

use crate::{debug_patches, drafts_modules, import_publics, pdb_objects, source_path};
use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_resolve_target::RelocTargetContext;
use bald_pe_write_debug::{ModuleMetadata, collect_pdb_modules_and_scopes};
use bald_pe_write_plan::OutSec;
use bald_pe_write_prepare::Prepared;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

pub struct Modules<'a> {
    pub(crate) modules: Vec<bald_pdb_model::Module<'a>>,
    pub(crate) type_imports: Vec<Vec<bald_pdb_model::TypeImport>>,
    pub(crate) placed: Option<(bald_pdb_msf_file::prefix::Batch, Vec<Vec<u8>>)>,
    /// The publics of what the linker defines: import slots and thunks, and
    /// COMMON symbols, which no input section's symbol record tells of.
    pub(crate) import_publics: Vec<(Vec<u8>, u16, u32, bool)>,
    pub(crate) source_names: Option<bald_pdb_source_names::Names>,
}

/// The output sections and the relocation table, which is only placed once
/// the image has its contents. A module's references to what is in no section
/// have the number after the last one's.
pub fn with_relocation_table(prepared: &Prepared<'_>) -> Vec<OutSec> {
    let mut sections = prepared.outsecs.clone();
    let last = sections.iter().map(OutSec::number).max().unwrap_or(0);
    let mut table = OutSec::unplaced(b".reloc", 0, 1, 0, false);
    table.number = std::num::NonZeroU16::new(last.wrapping_add(1));
    sections.push(table);
    sections
}

/// Whether the image will surely have a relocation table: some section in it
/// has the address of another of its object's.
pub fn has_relocation_site(par: &bald_par::Par, objects: &[CoffObject<'_>], prepared: &Prepared<'_>) -> bool {
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR64};
    par.iter(objects).zip(&prepared.placements).any(|(object, placements)| {
        let kept = |section: i32| {
            let section = usize::try_from(section).ok().and_then(|section| section.checked_sub(1));
            section.and_then(|section| placements.get(section)).is_some_and(|placement| !placement.dropped())
        };
        let address = |reloc: bald_coff_types::Reloc| {
            reloc.rtype == IMAGE_REL_AMD64_ADDR64
                && object.symbols.get(reloc.symbol.index()).is_some_and(|symbol| kept(symbol.section_number))
        };
        let mut sections = placements.kept().filter(|&(section, placement)| {
            !placement.folded
                && prepared.outsecs[placement.out.index()].has_raw
                && !object.is_droppable_section(section)
                && object.sections[section].size_of_raw_data != 0
        });
        object.header.machine == IMAGE_FILE_MACHINE_AMD64
            && sections.any(|(section, _)| object.relocs(section).any(address))
    })
}

/// Collect the modules, with `beside` done at the same time. `sections` are
/// the image's, with their numbers. `early` is where
/// they can be written as they are made, once `types` are merged.
#[expect(clippy::too_many_arguments, reason = "the link's parallelism, and what the modules are made of")]
pub fn collect<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    options: &bald_pe_write_plan::PeOptions,
    (prepared, sections): (&Prepared<'a>, &[OutSec]),
    (symbols, imports): (&Symbols<'_>, &ImportAddresses),
    early: Option<&bald_pdb_model::EarlyOutput<'_>>,
    types: Option<&bald_pe_pdb_prepared::PreparedTypes<'_>>,
    beside: impl FnOnce(&bald_par::Par) + Send,
) -> Result<Modules<'a>> {
    let patches = debug_patches(options);
    let debug_target = |oi: usize, reloc: bald_coff_types::Reloc| {
        let object = &objects[oi];
        bald_pe_resolve_target::resolve_target(
            object,
            &object.symbols.get(reloc.symbol.index())?,
            reloc.symbol,
            &RelocTargetContext {
                objects,
                local_rvas: symbols.local_rvas.object(oi, object, &prepared.placements[oi])?,
                placements: &prepared.placements[oi],
                comdats: &prepared.comdats[oi],
                ..symbols.name_context(prepared, imports)
            },
            bald_pe_resolve_target::DiscardedLocal::Winner,
        )
        .ok()
    };
    let (hidden, pdb_objects) = pdb_objects(objects, options);
    let omit_lto_summaries = !options.gnu_symbols;
    let mut beside = Some(beside);
    let drafted = drafts_modules(objects, options);
    // A module's stream is built as soon as its symbols are collected, from
    // the caches they are still in: but for incremental links, which record
    // those, and modules whose types may come from others.
    let input_bytes: usize = pdb_objects.iter().map(|&index| objects[index].data.len()).sum();
    let types = types.filter(|_| drafted);
    // Source names are made absolute under /PDBSOURCEPATH or, as lld-link
    // does, in the directory it links in, where Windows-absolute ones stay
    // as written. Modules share most headers: each thread resolves a name
    // once, the modules in parallel (Chromium's 23,844 took 1 s serially).
    let base = match &options.pdb_source_path {
        Some(base) => Some((base.clone(), false)),
        None => std::env::current_dir().ok().map(|cwd| (bald_input_file_name::of_path(&cwd).into_owned(), true)),
    };
    let interner = types.is_some().then(|| {
        bald_pdb_source_names::Interner::new(|name| {
            let name = bald_input_file_name::encode(name).into_owned();
            match &base {
                Some((_, true)) if bald_pe_write_types::is_absolute_pdb_path(&name) => name,
                Some((base, _)) => source_path(base, &name),
                None => name,
            }
        })
    });
    // Their objects, and the PDB's modules, by index.
    let mut import_publics = None;
    let mut collected = None;
    let mut collect = |out: Option<&dyn bald_pdb_model::OutputStream>| {
        let mut run = |par: &bald_par::Par| -> Result<_> {
            let placer = types.and_then(|types| types.placer(pdb_objects.len(), out));
            let draft = |par: &bald_par::Par, object: usize, module: &mut bald_pdb_model::Module<'a>| {
                if let (Some(types), Ok(index)) = (types, pdb_objects.binary_search(&object)) {
                    types.draft(par, index, module, placer.as_ref());
                }
            };
            let modules = par.in_place_scope(|par, scope| {
                scope.spawn(|par, _| {
                    if let Some(beside) = beside.take() {
                        beside(par);
                    }
                });
                // Of every name the linker defines, on one worker: after the
                // modules, all the others waited for it.
                scope.spawn(|_, _| import_publics = Some(self::import_publics(objects, prepared, symbols, imports)));
                collect_pdb_modules_and_scopes(
                    par,
                    objects,
                    &prepared.placements,
                    &symbols.definitions,
                    &symbols.local_rvas,
                    sections,
                    ModuleMetadata {
                        record_patches: patches.enabled(),
                        relocation_target: &debug_target,
                        image_base: options.image.base,
                        patch_inputs: patches.selected(),
                        comdats: Some(&prepared.comdats),
                        public_sources: symbols.public_sources.as_deref(),
                        code_publics: options.gnu_symbols,
                        collected: Some(&draft),
                        source_names: interner.as_ref(),
                    },
                )
            })?;
            Ok((modules, placer.map(bald_pdb_msf_file::place::Placer::finish).transpose()?))
        };
        collected = Some(run(par));
    };
    match (types, early) {
        // A PDB takes less than its objects do.
        (Some(_), Some(early)) => {
            early(par, input_bytes, &mut collect);
        }
        _ => collect(None),
    }
    let collected = collected.expect("an early output runs its callback");
    let ((mut modules, ltcg), placed) = collected?;
    let source_names = interner.map(bald_pdb_source_names::Interner::finish);
    if let Some((base, keep_absolute)) = base.as_ref().filter(|_| source_names.is_none()) {
        par.iter_mut(&mut modules).for_each_init(FxHashMap::<String, String>::default, |resolved, module| {
            let mut absolute = |name: &mut String| {
                if *keep_absolute && bald_pe_write_types::is_absolute_pdb_path(name) {
                    return;
                }
                if let Some(path) = resolved.get(name.as_str()) {
                    name.clone_from(path);
                } else {
                    let path = source_path(base, name);
                    resolved.insert(std::mem::replace(name, path.clone()), path);
                }
            };
            for name in &mut module.sources {
                absolute(name);
            }
            for (_, name) in &mut module.checksum_names {
                absolute(name);
            }
        });
    }
    if let Some(names) = &options.pdb_names {
        for (module, names) in modules.iter_mut().zip(names) {
            module.dbi_name = Some(names.clone());
        }
    }
    let modules: Vec<_> = modules
        .into_iter()
        .enumerate()
        .filter_map(|(index, module)| {
            (index >= hidden && !(omit_lto_summaries && objects[index].lto_summary.is_some())).then_some(module)
        })
        .collect();
    let type_imports = ltcg.imports(&pdb_objects)?;
    let import_publics = import_publics.expect("the scope waits for the linker's publics");
    Ok(Modules { modules, type_imports, placed, import_publics, source_names })
}
