#![forbid(unsafe_code)]

//! The PDB of an image.

use anyhow::{Result, ensure};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA;
use bald_error::implementation::integer_context as int_context;
use bald_pe_pdb as pdb;
use bald_pe_resolve_target::RelocTargetContext;
use bald_pe_write_debug::{ModuleMetadata, collect_pdb_modules_and_scopes};
use bald_pe_write_prepare::Prepared;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};

pub mod ltcg;

#[derive(Clone, Copy)]
enum DebugPatches<'a> {
    Disabled,
    All,
    Selected(&'a FxHashSet<String>),
}
impl<'a> DebugPatches<'a> {
    fn resolve(incremental: bool, record: bool, icf: bool, selected: Option<&'a FxHashSet<String>>) -> Self {
        if incremental && record && !icf { selected.map_or(Self::All, Self::Selected) } else { Self::Disabled }
    }

    fn enabled(self) -> bool {
        !matches!(self, Self::Disabled)
    }

    fn selected(self) -> Option<&'a FxHashSet<String>> {
        match self {
            Self::Disabled | Self::All => None,
            Self::Selected(inputs) => Some(inputs),
        }
    }
}

#[test]
fn patch_selection_distinguishes_unrestricted_from_empty_and_disabled() {
    let empty = FxHashSet::default();
    let all = DebugPatches::resolve(true, true, false, None);
    assert!(all.enabled() && all.selected().is_none());
    let none = DebugPatches::resolve(true, true, false, Some(&empty));
    assert!(none.enabled() && none.selected().unwrap().is_empty());
    for (link, record, icf) in [(false, true, false), (true, false, false), (true, true, true)] {
        let disabled = DebugPatches::resolve(link, record, icf, Some(&empty));
        assert!(!disabled.enabled() && disabled.selected().is_none());
    }
}

pub struct PdbOutput<'a> {
    /// The GUID and age in the PDB, if they are not the debug plan's.
    pub identity: Option<[u8; 20]>,
    pub bytes: Option<Vec<u8>>,
    pub patches: Vec<Vec<bald_pdb_model::C13Patch>>,
    /// For an incremental link, what its patches need of the PDB.
    pub incremental: Option<PdbRecord<'a>>,
    /// lld-link's LNK4099 warnings of modules linked without debug info.
    pub warnings: Vec<bald_pe_warning::Warning>,
    /// For an incremental link, per object, each input contribution's
    /// section, data CRC and where the PDB's DBI stream keeps that CRC
    /// (`bald_pdb_dbi::crc_positions`).
    pub crcs: Vec<Vec<(usize, u32, [usize; 2])>>,
}

/// An incremental link's module type states and use-count tables
/// (`pdb::Incremental`), by object.
pub struct PdbRecord<'a> {
    tables: pdb::Incremental<'a>,
    /// Each PDB module's object.
    objects: Vec<usize>,
    count: usize,
}

impl PdbRecord<'_> {
    /// Each object's module type state, empty for those patches do not change.
    pub fn states(&self, par: &bald_par::Par) -> Vec<Vec<u8>> {
        let mut states = Vec::new();
        let modules = self.tables.states(par);
        if modules.iter().any(|state| !state.is_empty()) {
            states.resize_with(self.count, Vec::new);
            for (&object, state) in self.objects.iter().zip(modules) {
                states[object] = state;
            }
        }
        states
    }

    /// The use-count tables an incremental link keeps for re-placing patches.
    pub fn uses(&self, par: &bald_par::Par) -> bald_pdb_uses::uses::UseTables<Vec<u8>> {
        self.tables.uses(par)
    }
}

fn debug_patches(options: &bald_pe_write_plan::PeOptions) -> DebugPatches<'_> {
    DebugPatches::resolve(
        options.incremental,
        options.incremental_record,
        options.icf.enabled(),
        options.incremental_inputs.as_ref(),
    )
}

/// Whether modules' streams are built as their symbols are collected, for the
/// file to take: not for incremental links, which record those, nor where
/// modules' types may come from others or the PDB takes a compiler's place,
/// whose identity depends on what became of its types.
pub fn drafts_modules(objects: &[CoffObject<'_>], options: &bald_pe_write_plan::PeOptions) -> bool {
    let patches = debug_patches(options);
    !patches.enabled()
        && patches.selected().is_none()
        && options.replaced_server().is_none()
        && !bald_pe_msvc_ltcg::Sources::any(objects)
}

#[expect(clippy::too_many_arguments)]
pub fn pdb<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    options: &bald_pe_write_plan::PeOptions,
    prepared: &Prepared<'a>,
    symbols: &Symbols<'_>,
    (imports, short_imports): (&ImportAddresses, &[ShortImport]),
    image: &[u8],
    phase: &mut dyn FnMut(&str),
    writer: Option<bald_pdb_model::OutputWriters<'_, '_>>,
    mut prepared_types: Option<bald_pe_pdb_prepared::PreparedTypes<'_>>,
    data_crcs: Option<&bald_pe_data_crcs::DataCrcs>,
) -> Result<PdbOutput<'a>> {
    let Some(debug) = prepared.debug_plan.as_ref().filter(|debug| debug.has_pdb()) else {
        return Ok(PdbOutput {
            identity: None,
            bytes: None,
            patches: Vec::new(),
            incremental: None,
            warnings: Vec::new(),
            crcs: Vec::new(),
        });
    };
    let patches = debug_patches(options);
    let debug_target = |oi: usize, reloc: bald_coff_types::Reloc| {
        let object = &objects[oi];
        bald_pe_resolve_target::resolve_target(
            object,
            object.symbols.get(reloc.symbol.index())?,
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
    // Directive-only IR views preserve link policy, but are not LLD PDB compilands.
    let hidden = bald_pe_write_types::pdb_hidden_objects(objects.iter().map(|o| o.name.as_str()));
    let omit_lto_summaries = !options.gnu_symbols;
    let pdb_objects: Vec<_> = (hidden..objects.len())
        .filter(|&index| !(omit_lto_summaries && objects[index].lto_summary.is_some()))
        .collect();
    // Keep module/input-section order while each object's contribution scan
    // runs independently. The first contribution still identifies its module.
    let contributes = |object: usize, index: usize| {
        let placement = &prepared.placements[object][index];
        !placement.dropped() && !placement.folded && prepared.outsecs[placement.out.index()].number() != 0
    };
    // The contributions and the linker's own modules need nothing of the
    // objects' modules: found beside them, they take no time of their own.
    let split = bald_pe_msvc_ltcg::Sources::any(objects);
    let find = |par: &bald_par::Par| -> Result<_> {
        // The code of all /GL modules is in one object, their symbols in
        // others: each section is its own module's contribution.
        let owners = if split { ltcg::owners(objects, &pdb_objects, &prepared.comdats)? } else { None };
        let grouped: Vec<Result<Vec<bald_pdb_model::Contribution>>> = par
            .iter(&pdb_objects)
            .enumerate()
            .map(|(module, &object_index)| {
                let object = &objects[object_index];
                let owners = owners.as_ref().filter(|(owner, _)| *owner == object_index).map(|(_, modules)| modules);
                let mut contributions = Vec::new();
                for (index, placement) in prepared.placements[object_index].kept() {
                    if !contributes(object_index, index) {
                        continue;
                    }
                    let section = &object.sections[index];
                    let size = section.contribution_size();
                    let number = prepared.outsecs[placement.out.index()].number();
                    // The relocation pass took the CRC of each section it
                    // copied: all but those of sections with no bytes in the
                    // file.
                    let data_crc = match data_crcs {
                        Some(crcs)
                            if section.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                                && prepared.outsecs[placement.out.index()].has_raw =>
                        {
                            crcs.get(object_index, index)
                        }
                        _ => {
                            bald_pdb_model::data_crc(object.data, section.pointer_to_raw_data, section.size_of_raw_data)
                        }
                    };
                    let module = owners.and_then(|modules| modules[index]).unwrap_or(module);
                    contributions.push(bald_pdb_model::Contribution {
                        module: u16::try_from(module).map_err(|e| int_context(e, "PDB module index exceeds u16"))?,
                        section: number,
                        offset: u32::try_from(placement.off)
                            .map_err(|error| int_context(error, "PDB contribution offset exceeds u32"))?,
                        size,
                        characteristics: section.characteristics,
                        data_crc,
                    });
                }
                Ok(contributions)
            })
            .collect();
        let grouped = grouped.into_iter().collect::<Result<Vec<_>>>()?;
        // Where each PDB module's contributions start.
        let starts: Vec<usize> = grouped
            .iter()
            .scan(0, |at, group| {
                let start = *at;
                *at += group.len();
                Some(start)
            })
            .collect();
        let mut contributions = Vec::with_capacity(grouped.iter().map(Vec::len).sum());
        for group in grouped {
            contributions.extend(group);
        }
        let library = |path: &str| match &options.pdb_source_path {
            Some(base) => source_path(base, path),
            None => bald_pe_write_types::pdb_working_path(path),
        };
        let synthetic = bald_pe_pdb_synthetic::synthetic(
            par,
            &bald_pe_pdb_synthetic::Inputs {
                objects,
                prepared,
                imports: short_imports,
                thunks: &imports.thunks,
                chunks: &imports.chunks,
                image,
                inputs: &contributions,
                library: &library,
                groups: !options.mingw_symbols(),
            },
        );
        Ok((contributions, starts, synthetic))
    };
    let drafted = drafts_modules(objects, options);
    // A module's stream is built as soon as its symbols are collected, from
    // the caches they are still in: but for incremental links, which record
    // those, and modules whose types may come from others.
    let input_bytes: usize = pdb_objects.iter().map(|&index| objects[index].data.len()).sum();
    let types = prepared_types.as_ref().filter(|_| drafted);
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
    let mut found = None;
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
                scope.spawn(|par, _| found = Some(find(par)));
                // Of every name the linker defines, on one worker: after the
                // modules, all the others waited for it.
                scope.spawn(|_, _| import_publics = Some(self::import_publics(objects, prepared, symbols, imports)));
                collect_pdb_modules_and_scopes(
                    par,
                    objects,
                    &prepared.placements,
                    &symbols.definitions,
                    &symbols.local_rvas,
                    &prepared.outsecs,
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
    match (types, writer.as_ref().map(|writers| writers.early)) {
        // A PDB takes less than its objects do.
        (Some(_), Some(early)) => {
            early(par, input_bytes, &mut collect);
        }
        _ => collect(None),
    }
    let collected = collected.expect("an early output runs its callback");
    let ((mut modules, ltcg), placed) = collected?;
    let (contributions, starts, synthetic) = found.expect("the scope waits for the contributions")?;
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
    let mut modules: Vec<_> = modules
        .into_iter()
        .enumerate()
        .filter_map(|(index, module)| {
            (index >= hidden && !(omit_lto_summaries && objects[index].lto_summary.is_some())).then_some(module)
        })
        .collect();
    if let (Some(types), Some(placed)) = (&mut prepared_types, placed) {
        types.place(placed, &mut modules)?;
    }
    // Linker-defined publics include import slots/thunks and allocated
    // COMMONs, which have no ordinary input-section symbol record.
    let import_publics = import_publics.expect("the scope waits for the linker's publics");
    let linker_publics: Vec<_> = import_publics
        .iter()
        .map(|(name, section, offset, function)| bald_pdb_model::PublicSymbol {
            name: name.as_slice(),
            section: *section,
            offset: *offset,
            function: *function,
        })
        .collect();
    let section_names: Vec<(u16, &[u8])> =
        prepared.outsecs.iter().filter_map(|out| Some((out.number?.get(), out.name.as_slice()))).collect();
    phase("pe-pdb-collect-modules");
    let size_hint = writer.as_ref().map(|writers| writers.size_hint);
    let early = writer.as_ref().map(|writers| writers.early);
    let type_imports = ltcg.imports(&pdb_objects)?;
    let build_options = pdb::BuildOptions {
        type_imports: &type_imports,
        size_hint,
        early,
        source_names: source_names.as_ref(),
        publics: &linker_publics,
        linker_contributions: &synthetic.contributions,
        groups: &synthetic.groups,
        imports: &synthetic.imports,
        incremental_inputs: patches.selected(),
        page_size: options.pdb_page_size,
        type_server_dir: options.type_server_dir.as_deref(),
        type_server_inputs: &options.type_server_inputs,
        ifcs: options.ifcs.as_deref(),
        replaced_server: options.replaced_server(),
        guid_of_contents: options.guid_of_pdb(),
        injected_sources: &options.natvis,
        named_streams: &options.pdb_streams,
        linker: options.pdb_environment.as_ref().map(|[cwd, exe, pdb, command]| bald_pdb_linker::Environment {
            cwd,
            exe,
            pdb,
            command,
            sections: &section_names,
        }),
    };
    // Without a mapped-output writer, the PDB is built in memory.
    let mut bytes = Vec::new();
    let mut into_bytes = |size, populate: &mut dyn FnMut(&mut [u8]) -> Result<()>| {
        bytes.resize(size, 0);
        populate(&mut bytes)
    };
    let buffered = writer.is_none();
    let write = |full: &mut bald_pdb_model::OutputWriter<'_>,
                 stripped: Option<&mut bald_pdb_model::OutputWriter<'_>>| {
        pdb::write_pdb_with_prepared_types_timed(
            par,
            debug.guid,
            options.image.machine,
            &mut modules,
            image,
            &contributions,
            build_options,
            prepared_types,
            phase,
            full,
            stripped,
        )
    };
    let written = match writer {
        Some(writers) => write(writers.full, writers.stripped),
        None => write(&mut into_bytes, None),
    }?;
    let output = buffered.then_some(bytes);
    // Patches and states remain indexed by input object, including omitted views.
    let mut patches = vec![Vec::new(); objects.len()];
    for ((&object, module), &references) in pdb_objects.iter().zip(&mut modules).zip(&written.reference_bytes) {
        let input_patches = &mut patches[object];
        *input_patches = std::mem::take(&mut module.c13_patches);
        for patch in input_patches {
            // Module streams end with C13 followed by the global-reference list.
            patch.c13 = module.c13.len() + references - patch.c13;
        }
    }
    // The contributions are by object and section, in order: each module's
    // from its start, over millions of sections, in parallel.
    let mut crcs = vec![Vec::new(); objects.len()];
    if !written.crc_positions.is_empty() {
        ensure!(written.crc_positions.len() == contributions.len(), "PDB contributions out of step");
        let found: Vec<Vec<(usize, u32, [usize; 2])>> = par
            .iter(&pdb_objects)
            .zip(&starts)
            .map(|(&object, &start)| {
                let mut at = start;
                let sections = prepared.placements[object].kept().map(|(index, _)| index);
                (sections.filter(|&index| contributes(object, index)))
                    .map(|index| {
                        at += 1;
                        (index, contributions[at - 1].data_crc, written.crc_positions[at - 1])
                    })
                    .collect()
            })
            .collect();
        for (&object, found) in pdb_objects.iter().zip(found) {
            crcs[object] = found;
        }
    }
    // Millions of small allocations: free them on every worker.
    par.into_iter(modules).for_each(drop);
    drop(contributions);
    phase("pe-pdb-free-inputs");
    let incremental =
        written.incremental.map(|tables| PdbRecord { tables, objects: pdb_objects, count: objects.len() });
    let identity = (options.guid_of_pdb() || written.kept_age.is_some()).then(|| {
        let mut identity = [0; 20];
        identity[..16].copy_from_slice(&written.guid);
        identity[16..].copy_from_slice(&written.kept_age.unwrap_or(1).to_le_bytes());
        identity
    });
    Ok(PdbOutput { identity, crcs, bytes: output, patches, incremental, warnings: written.warnings })
}

/// PDB publics without ordinary input-section records: import slots, thunks,
/// local IAT slots, COMMONs and weak aliases. Rows are (name, section, offset, function).
fn import_publics(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    imports: &ImportAddresses,
) -> Vec<(Vec<u8>, u16, u32, bool)> {
    let place = |rva: u64| {
        prepared.order.iter().find_map(|out| {
            let section = &prepared.outsecs[out.index()];
            (section.rva <= rva && rva - section.rva < section.size)
                .then(|| (section.number(), (rva - section.rva) as u32))
        })
    };
    let slots = imports.slots.iter().map(|(name, &rva)| {
        let name = [b"__imp_".as_slice(), name.as_slice()].concat();
        (name, rva, false)
    });
    // An ARM64EC image's auxiliary table copy's entries are no functions.
    let thunks = (imports.thunks.iter())
        .map(|(name, &rva)| (name.as_slice().to_vec(), rva, !(prepared.arm64ec && name.starts_with(b"__auximpcopy_"))));
    // lld-link's synthetic symbols of the delay-load code, which its PDB
    // lists as publics that are no functions.
    let delay = prepared.delay_layout.map(|layout| {
        let text = prepared.outsecs[layout.text.index()].rva + layout.text_off;
        (prepared.delay_plan.code_symbols().into_iter())
            .map(move |(name, offset)| (name.into_bytes(), text + offset, false))
    });
    let mut publics: Vec<_> = slots
        .chain(thunks)
        .chain(delay.into_iter().flatten())
        .filter(|(name, _, _)| symbols.definitions.get(name.as_slice()).is_none())
        .filter_map(|(name, rva, function)| {
            let (section, offset) = place(rva)?;
            Some((name, section, offset, function))
        })
        .collect();
    if let Some(out) = prepared.common_out {
        let base = prepared.outsecs[out.index()].rva;
        publics.extend(prepared.common_place.iter().filter_map(|(&name, &offset)| {
            let definition = symbols.definitions.get(name)?;
            if definition.source().is_some() || base.checked_add(offset)? != definition.rva {
                return None;
            }
            let (section, offset) = place(definition.rva)?;
            Some((name.to_vec(), section, offset, false))
        }));
    }
    publics.extend(prepared.script_commons.iter().filter(|common| common.elsewhere.is_some()).filter_map(|common| {
        let definition = symbols.definitions.get(common.name).filter(|definition| definition.source().is_none())?;
        let (section, offset) = place(definition.rva)?;
        Some((common.name.to_vec(), section, offset, false))
    }));
    publics.extend(symbols.local_import_publics.iter().filter_map(|&name| {
        let definition = symbols.definitions.get(name)?;
        let (section, offset) = place(definition.rva)?;
        Some((name.to_vec(), section, offset, false))
    }));
    // Weak aliases have no section-backed input public of their own.
    // Resolve them with the same policy as CodeView/runtime references.
    let context = symbols.name_context(prepared, imports);
    let thunk_addresses = std::cell::OnceCell::<rustc_hash::FxHashSet<u64>>::new();
    for &name in prepared.coff_weak_by_source.keys().chain(symbols.alias_publics.iter()) {
        let source = symbols
            .definitions
            .get(name)
            .and_then(|definition| definition.source())
            .map(|(object, symbol)| (&objects[object], &objects[object].symbols[symbol]));
        // Strong definitions already have a module public under this spelling.
        if source.is_some_and(|(object, symbol)| object.symbol_name(symbol) == name) {
            continue;
        }
        let Ok(target) = bald_pe_resolve_target::resolve_name(name, &context, || None) else {
            continue;
        };
        if target.absolute() {
            continue;
        }
        let Some((section, offset)) = place(target.rva) else {
            continue;
        };
        let function = source.map_or_else(
            || thunk_addresses.get_or_init(|| imports.thunks.values().copied().collect()).contains(&target.rva),
            |(_, symbol)| bald_coff_types::is_function_type(symbol.sym_type),
        );
        publics.push((name.to_vec(), section, offset, function));
    }
    publics.extend(symbols.definitions.entries().filter_map(|(name, definition)| {
        if definition.source().is_some() {
            return None;
        }
        let section = prepared.outsecs.get(definition.out.index())?;
        let number = section.number();
        if number == 0 || definition.rva < section.rva || definition.rva - section.rva > section.size {
            return None;
        }
        Some((
            name.to_vec(),
            number,
            (definition.rva - section.rva) as u32,
            section.chars & bald_coff_types::IMAGE_SCN_CNT_CODE != 0,
        ))
    }));
    publics.sort_unstable();
    publics.dedup_by(|a, b| a.0 == b.0);
    publics
}

/// lld-link's pdbMakeAbsolute() of `path` under `base`.
fn source_path(base: &str, path: &str) -> String {
    bald_pe_write_types::pdb_absolute_path(base, path)
}
