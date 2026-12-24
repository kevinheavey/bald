use anyhow::{Context, Result, bail, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_index::SectionFamilies;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE};
use bald_error::implementation::integer_context as int_context;
use bald_pe_export as export;
use bald_pe_pdb as pdb;
use bald_pe_resolve_target::{RelocTargetContext, resolve_name};
use bald_pe_write_debug::{ModuleMetadata, collect_pdb_modules_and_scopes};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::ExportSymbol;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};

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

/// Write the export table. A target resolves as an undefined reference to
/// it would: to a definition, the image base (RVA 0), or an import's thunk
/// or `__imp_` slot, as lld-link exports them. An absolute target exports
/// its value less `image_base`, which must fit an unsigned RVA on PE32+.
/// PE32 keeps native address wrapping; forced unresolved exports are inspection output.
/// The other target of a duplicate export lld-link ignored must resolve too.
pub fn write_exports(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    (symbols, imports): (&Symbols<'_>, &ImportAddresses),
    image_base: u64,
    export_timestamp: Option<u32>,
    // A relink's reuse, and an ARM64EC image's export thunks' RVAs.
    (reuse, thunks): (Option<&bald_relink_reuse::Session>, &FxHashMap<bstr::BString, u64>),
    error_limit: (usize, bool),
) -> Result<[u64; 2]> {
    let (Some(section_index), Some(plan)) = (prepared.edata_idx, &prepared.edata_plan) else {
        return Ok(input_edata(prepared));
    };
    let context = symbols.name_context(prepared, imports);
    let mut rvas = FxHashMap::default();
    let mut missing = Vec::new();
    for request in &prepared.export_requests {
        if request.is_forwarder() {
            continue;
        }
        let which = if *request.target_name() == request.name {
            format!("exported symbol `{}`", request.name)
        } else {
            format!("exported symbol `{}` targets symbol `{}`, which", request.name, request.target_name())
        };
        match resolve_name(request.target_name().as_slice(), &context, || None) {
            Ok(target) if target.absolute() => {
                let rva = if prepared.i386 || target.unresolved() {
                    target.rva.wrapping_sub(image_base) & u64::from(u32::MAX)
                } else {
                    target.rva.checked_sub(image_base).and_then(|rva| u32::try_from(rva).ok()).map(u64::from)
                        .with_context(|| format!(
                            "{which}: absolute address {:#x} cannot be represented as a 32-bit RVA relative to image base {image_base:#x}",
                            target.rva,
                        ))?
                };
                rvas.insert(request.target_name().clone(), rva);
            }
            Ok(target) => {
                rvas.insert(request.target_name().clone(), target.rva);
            }
            Err(_) => missing.push(format!("{which} is undefined")),
        }
    }
    // An ARM64EC image's exported functions' entries are export thunks.
    rvas.extend(thunks.iter().map(|(key, &rva)| (key.clone(), rva)));
    for (name, target) in &prepared.dropped_exports {
        if resolve_name(target.as_slice(), &context, || None).is_err() {
            missing.push(format!(
                "exported symbol `{name}` targets symbol `{target}` in an ignored duplicate \
                 export, which is undefined"
            ));
        }
    }
    if !missing.is_empty() {
        return Err(bald_pe_locations::failure(missing, error_limit));
    }
    let section = &prepared.outsecs[section_index.index()];
    let bytes = if let Some(session) = reuse {
        let mut key = bald_relink_reuse::Key::default();
        key.bytes(b"pe-exports");
        key.bytes(format!("{plan:?}").as_bytes());
        key.word(section.rva + prepared.edata_offset);
        let mut ordered: Vec<_> = rvas.iter().collect();
        ordered.sort_by_key(|(name, _)| *name);
        for (name, rva) in ordered {
            key.bytes(name.as_slice());
            key.word(*rva);
        }
        session.generate_export_metadata(key.finish(), || {
            export::write(plan, section.rva + prepared.edata_offset, &rvas)
        })?
    } else {
        std::sync::Arc::from(export::write(plan, section.rva + prepared.edata_offset, &rvas)?)
    };
    let at = usize::try_from(section.file_off + prepared.edata_offset)
        .map_err(|e| int_context(e, "PE export file offset exceeds usize"))?;
    let end = at.checked_add(bytes.len()).context("PE export output range overflows usize")?;
    file.get_mut(at..end).context("PE export output range exceeds the image")?.copy_from_slice(&bytes);
    if let Some(timestamp) = export_timestamp {
        Le::put_at::<u32>(file, at + 4, timestamp);
    }
    Ok([section.rva + prepared.edata_offset, plan.size])
}

/// An input `.edata` section, when no table was synthesized, is the
/// export directory, as lld-link and GNU ld advertise it.
fn input_edata(prepared: &Prepared<'_>) -> [u64; 2] {
    let Some(&index) = prepared.out_index.get(b".edata".as_slice()) else {
        return [0, 0];
    };
    let section = &prepared.outsecs[index.index()];
    let size = prepared.original_size(index);
    if section.name != b".edata" || section.rva == 0 || size == 0 {
        return [0, 0];
    }
    [section.rva, size]
}

pub fn exception_directory(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<[u64; 2]> {
    let record_size = if prepared.arm64 { 8usize } else { 12usize };
    let Some(&index) = prepared.out_index.get(b".pdata".as_slice()) else {
        return Ok([0, 0]);
    };
    let section = &prepared.outsecs[index.index()];
    // An incremental link's reserve after the records is not part of the table.
    let size = prepared
        .reserves
        .get(index.index())
        .filter(|reserve| reserve.1 != 0)
        .map_or(prepared.original_size(index), |reserve| reserve.0);
    let section_size = usize::try_from(size).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
    if prepared.i386 {
        // x86 has no x64 RUNTIME_FUNCTION format. Preserve the input table
        // and advertise its range as LLD does, without sorting x64 records.
        return Ok(if section.rva == 0 || size == 0 { [0, 0] } else { [section.rva, size] });
    }
    if !section_size.is_multiple_of(record_size) {
        let sizes = (size, record_size as u64);
        return Err(bald_pe_image_layout::pdata::partial_records(objects, prepared, index, sizes, |_, _| true));
    }
    if section.rva == 0 || section_size < record_size {
        return Ok([0, 0]);
    }
    let count = section_size / record_size;
    let base = usize::try_from(section.file_off).map_err(|e| int_context(e, "PE .pdata file offset exceeds usize"))?;
    let end = count.checked_mul(record_size).and_then(|size| base.checked_add(size));
    if end.is_none_or(|end| end > file.len()) {
        bail!(
            ".pdata claims {count} records of {record_size} bytes at {base:#x}, past the {:#x}-byte image",
            file.len()
        );
    }
    let records = &mut file[base..end.unwrap()];
    let key = reuse.map(|_| {
        let mut key = bald_relink_reuse::Key::default();
        key.bytes(b"pe-exception-order");
        key.word(record_size as u64);
        key.bytes(records);
        key.finish()
    });
    if !reuse.zip(key).is_some_and(|(session, key)| session.reuse::<false>(key, records)) {
        if prepared.arm64 {
            sort_exception_records::<8>(par, records);
        } else {
            sort_exception_records::<12>(par, records);
        }
        if let Some((session, key)) = reuse.zip(key) {
            session.record(key, records);
        }
    }
    // GNU strip and objcopy take the whole section for the table: repeat the
    // last record over the reserve, so that it stays sorted.
    if prepared.gnu_ld
        && let Some(&(start, len)) = prepared.reserves.get(index.index()).filter(|reserve| reserve.1 != 0)
    {
        let at = base + usize::try_from(start).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
        let len = usize::try_from(len).map_err(|e| int_context(e, "PE .pdata size exceeds usize"))?;
        let (table, reserve) = file.split_at_mut(at);
        let last = &table[at - record_size..];
        let len = len.min(reserve.len());
        reserve[..len].chunks_exact_mut(record_size).for_each(|record| record.copy_from_slice(last));
    }
    Ok([section.rva, size])
}

fn sort_exception_records<const N: usize>(par: &bald_par::Par, bytes: &mut [u8]) {
    let (records, remainder) = bytes.as_chunks_mut::<N>();
    debug_assert!(remainder.is_empty());
    par.sort_by_key(records, |record| Le::get_at::<u32>(record, 0));
}

pub fn import_directories(prepared: &Prepared<'_>, addresses: &ImportAddresses) -> [u64; 4] {
    if let Some(import) = prepared.traditional_import {
        let section = &prepared.outsecs[import.out.index()];
        let rva = section.rva;
        return [
            rva + import.dir_off,
            if prepared.gnu_ld { section.size - import.dir_off } else { import.dir_size },
            rva + import.iat_off,
            import.iat_size,
        ];
    }
    if prepared.idata_section.is_some() {
        return [
            addresses.idata_rva + prepared.idata_plan.dir_off,
            if prepared.gnu_ld { prepared.idata_plan.size } else { prepared.idata_plan.dir_size },
            addresses.idata_rva + prepared.idata_plan.iat_off,
            prepared.idata_plan.iat_size,
        ];
    }
    [0; 4]
}

pub fn type_sources<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    omit_lto_summaries: bool,
) -> Result<Vec<bald_pdb_model::TypeSource<'a>>> {
    par.iter(objects)
        .filter(|object| !(omit_lto_summaries && object.lto_summary.is_some()))
        .map(|object| Ok(bald_pdb_model::TypeSource { name: &object.name, types: object.codeview_types()? }))
        .collect()
}

pub struct PdbOutput<'a> {
    /// The GUID in the PDB, if it is not the debug plan's.
    pub guid: Option<[u8; 16]>,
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
    prepared_types: Option<pdb::PreparedTypes<'_>>,
    data_crcs: Option<&bald_pe_data_crcs::DataCrcs>,
) -> Result<PdbOutput<'a>> {
    let Some(debug) = prepared.debug_plan.as_ref().filter(|debug| debug.has_pdb()) else {
        return Ok(PdbOutput {
            guid: None,
            bytes: None,
            patches: Vec::new(),
            incremental: None,
            warnings: Vec::new(),
            crcs: Vec::new(),
        });
    };
    let patches = DebugPatches::resolve(
        options.incremental,
        options.incremental_record,
        options.icf.enabled(),
        options.incremental_inputs.as_ref(),
    );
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
                ..symbols.name_context(prepared, imports)
            },
            bald_pe_resolve_target::DiscardedLocal::Winner,
        )
        .ok()
    };
    let (mut modules, ltcg) = collect_pdb_modules_and_scopes(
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
        },
    )?;
    // Source names are made absolute under /PDBSOURCEPATH or, as lld-link
    // does, in the directory it links in, where Windows-absolute ones stay
    // as written. Modules share most headers: each thread resolves a name
    // once, the modules in parallel (Chromium's 23,844 took 1 s serially).
    let base = match &options.pdb_source_path {
        Some(base) => Some((base.clone(), false)),
        None => std::env::current_dir().ok().map(|cwd| (bald_input_file_name::of_path(&cwd).into_owned(), true)),
    };
    if let Some((base, keep_absolute)) = &base {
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
    // Directive-only IR views preserve link policy, but are not LLD PDB compilands.
    let hidden = bald_pe_write_types::pdb_hidden_objects(objects.iter().map(|o| o.name.as_str()));
    let omit_lto_summaries = !options.gnu_symbols;
    let pdb_objects: Vec<_> = (hidden..objects.len())
        .filter(|&index| !(omit_lto_summaries && objects[index].lto_summary.is_some()))
        .collect();
    let mut modules: Vec<_> = modules
        .into_iter()
        .enumerate()
        .filter_map(|(index, module)| {
            (index >= hidden && !(omit_lto_summaries && objects[index].lto_summary.is_some())).then_some(module)
        })
        .collect();
    // Linker-defined publics include import slots/thunks and allocated
    // COMMONs, which have no ordinary input-section symbol record.
    let import_publics = import_publics(objects, prepared, symbols, imports);
    let linker_publics: Vec<_> = import_publics
        .iter()
        .map(|(name, section, offset, function)| bald_pdb_model::PublicSymbol {
            name: name.as_slice(),
            section: *section,
            offset: *offset,
            function: *function,
        })
        .collect();
    phase("pe-pdb-collect-modules");
    // Keep module/input-section order while each object's contribution scan
    // runs independently. The first contribution still identifies its module.
    let contributes = |object: usize, index: usize| {
        let placement = &prepared.placements[object][index];
        !placement.dropped() && !placement.folded && prepared.outsecs[placement.out.index()].number() != 0
    };
    let grouped: Vec<Result<Vec<bald_pdb_model::Contribution>>> = par
        .iter(&pdb_objects)
        .enumerate()
        .map(|(module, &object_index)| {
            let object = &objects[object_index];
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
                    _ => bald_pdb_model::data_crc(object.data, section.pointer_to_raw_data, section.size_of_raw_data),
                };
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
    phase("pe-pdb-collect");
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
    let section_names: Vec<(u16, &[u8])> =
        prepared.outsecs.iter().filter_map(|out| Some((out.number?.get(), out.name.as_slice()))).collect();
    phase("pe-pdb-synthetic");
    let size_hint = writer.as_ref().map(|writers| writers.size_hint);
    let type_imports = ltcg.imports(&pdb_objects)?;
    let build_options = pdb::BuildOptions {
        type_imports: &type_imports,
        size_hint,
        publics: &linker_publics,
        linker_contributions: &synthetic.contributions,
        groups: &synthetic.groups,
        imports: &synthetic.imports,
        incremental_inputs: patches.selected(),
        page_size: options.pdb_page_size,
        type_server_dir: options.type_server_dir.as_deref(),
        type_server_inputs: &options.type_server_inputs,
        ifcs: options.ifcs.as_deref(),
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
    let guid = options.guid_of_pdb().then_some(written.guid);
    Ok(PdbOutput { guid, crcs, bytes: output, patches, incremental, warnings: written.warnings })
}

pub fn exported_symbols(prepared: &Prepared<'_>, symbols: &Symbols<'_>, gnu: bool) -> Vec<ExportSymbol> {
    prepared
        .export_requests
        .iter()
        .map(|request| {
            // Deliberately unlike lld-link and GNU ld, which import such an
            // export as code: a client naming it without dllimport would
            // read its thunk's bytes. As DATA, MinGW auto-imports it and an
            // MSVC-style link reports it undefined.
            let inferred_data = !gnu
                && !request.is_forwarder()
                && symbols.definitions.get(request.target_name().as_slice()).is_some_and(|definition| {
                    // Code is executable or flagged code; a function in
                    // an executable section lacking CNT_CODE still needs
                    // its thunk.
                    prepared.outsecs[definition.out.index()].chars & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) == 0
                });
            ExportSymbol {
                name: request.name.clone(),
                target: Some(request.export_target()),
                ordinal: request.ordinal,
                explicit_ordinal: request.explicit_ordinal,
                is_data: request.data || inferred_data,
                noname: request.noname,
                private: request.private,
                is_constant: request.constant,
                renames: request.renames.clone(),
            }
        })
        .collect()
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

#[derive(Clone, Copy)]
enum TlsDirectory {
    Pe32,
    Pe32Plus,
}
impl TlsDirectory {
    fn symbol(self) -> &'static [u8] {
        match self {
            Self::Pe32 => b"__tls_used",
            Self::Pe32Plus => b"_tls_used",
        }
    }
    fn size(self) -> u64 {
        match self {
            Self::Pe32 => 24,
            Self::Pe32Plus => 40,
        }
    }
}

type TlsMetadata = ([u64; 2], Vec<(u32, u16)>);

pub fn tls(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    i386: bool,
    record: bool,
) -> Result<TlsMetadata> {
    let format = if i386 { TlsDirectory::Pe32 } else { TlsDirectory::Pe32Plus };
    let Some(definition) = symbols.definitions.get(format.symbol()) else {
        return Ok(([0, 0], Vec::new()));
    };
    let directory = tls_directory(objects, prepared, definition, format)?;
    let alignments = if prepared.gnu_ld {
        Vec::new()
    } else {
        set_tls_alignment(par, file, objects, prepared, definition, format, record)
    };
    Ok((directory, alignments))
}

/// A TLS directory must fit initialized storage before its fields are patched
/// or its fixed-size data-directory entry is advertised to the loader.
fn tls_directory(
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    definition: &bald_pe_write_plan::Def,
    format: TlsDirectory,
) -> Result<[u64; 2]> {
    let size = format.size();
    let section = &prepared.outsecs[definition.out.index()];
    ensure!(
        section.has_raw
            && definition
                .rva
                .checked_sub(section.rva)
                .and_then(|offset| offset.checked_add(size))
                .is_some_and(|end| end <= section.raw_size()),
        "TLS directory extends past its initialized output section"
    );
    if let Some((object, symbol)) = definition.source() {
        let object = &objects[object];
        let symbol = &object.symbols[symbol];
        let section = &object.sections[symbol.section_number as usize - 1];
        ensure!(
            section.pointer_to_raw_data != 0
                && section.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0
                && u64::from(symbol.value) + size <= u64::from(section.size_of_raw_data),
            "TLS directory extends past its containing input section"
        );
    }
    Ok([definition.rva, size])
}

/// The TLS directory's Characteristics carry the largest input TLS alignment.
fn set_tls_alignment(
    par: &bald_par::Par,
    file: &mut [u8],
    objects: &[CoffObject<'_>],
    prepared: &Prepared<'_>,
    directory: &bald_pe_write_plan::Def,
    format: TlsDirectory,
    record: bool,
) -> Vec<(u32, u16)> {
    let mut providers = Vec::new();
    let Some(_) = prepared.out_index.get(b".tls".as_slice()) else {
        return providers;
    };
    let alignments: Vec<_> = par
        .iter(&prepared.placements)
        .zip(objects)
        .map(|(placements, object)| {
            if !object.has_sections(SectionFamilies::TLS) {
                return 0;
            }
            placements
                .iter()
                .zip(&object.sections)
                .enumerate()
                .filter(|(index, (placement, _))| {
                    let name = object.section_name_at(*index);
                    !placement.dropped() && !placement.folded && bald_coff_types::section_family::is_tls(name)
                })
                .map(|(_, (_, header))| bald_coff_types::align_of_characteristics(header.characteristics))
                .max()
                .unwrap_or(0)
                .min(8192)
        })
        .collect();
    if record {
        let nonzero = alignments.iter().enumerate().filter(|&(_, &alignment)| alignment != 0);
        providers.extend(nonzero.map(|(oi, &alignment)| (oi as u32, alignment as u16)));
    }
    let align = alignments.into_iter().max().unwrap_or(0).min(8192);
    let section = &prepared.outsecs[directory.out.index()];
    // `tls_directory` has already bounded the directory by the section's
    // initialized bytes; never patch beyond them into a neighbour.
    let Some(at) = (directory.rva + (format.size() - 4))
        .checked_sub(section.rva)
        .filter(|&offset| offset + 4 <= section.raw_size())
        .and_then(|offset| usize::try_from(section.file_off + offset).ok())
    else {
        return providers;
    };
    let Some(field) = file.get_mut(at..at + 4) else {
        return providers;
    };
    let bits = if align == 0 { 0 } else { (align.trailing_zeros() + 1) << 20 };
    let value = u32::from_le_bytes(field.try_into().unwrap());
    let value = (value & !bald_coff_types::IMAGE_SCN_ALIGN_MASK) | bits;
    field.copy_from_slice(&value.to_le_bytes());
    providers
}

pub fn write_delay_imports(
    file: &mut [u8],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    addresses: &ImportAddresses,
    image_base: u64,
) -> Result<Vec<(u64, u16)>> {
    let Some(layout) = prepared.delay_layout else {
        return Ok(Vec::new());
    };
    // The helper is stdcall on x86: `___delayLoadHelper2@8`.
    let helper_name: &[u8] = if prepared.i386 { b"___delayLoadHelper2@8" } else { b"__delayLoadHelper2" };
    let context = symbols.name_context(prepared, addresses);
    // An ARM64EC helper may be defined only in its ARM64EC spelling, which
    // the plain name aliases as it does for the entry point.
    let mut helper = bald_pe_resolve_target::resolve_name(helper_name, &context, || None);
    if helper.is_err()
        && let Some(ec) = bald_pe_arm64ec_names::mangled(helper_name).filter(|_| prepared.arm64ec)
        && let Ok(found) = bald_pe_resolve_target::resolve_name(&ec, &context, || None)
    {
        helper = Ok(found);
    }
    let helper =
        helper.with_context(|| format!("undefined delay import helper {}", String::from_utf8_lossy(helper_name)))?;
    let helper_rva = if helper.absolute() { helper.rva.wrapping_sub(image_base) } else { helper.rva };
    let rva = |id: bald_pe_write_types::OutputSectionId, offset| prepared.outsecs[id.index()].rva + offset;
    let output = bald_pe_delay_import::write(
        &prepared.delay_plan,
        (rva(layout.data, 0), rva(layout.writable, layout.writable_off)),
        rva(layout.text, layout.text_off),
        rva(layout.xdata, layout.xdata_off),
        image_base,
        helper_rva,
    )?;
    for (id, offset, bytes) in [
        (layout.data, 0, &output.data),
        (layout.writable, layout.writable_off, &output.writable),
        (layout.text, layout.text_off, &output.text),
        (layout.pdata, layout.pdata_off, &output.pdata),
        (layout.xdata, layout.xdata_off, &output.xdata),
    ] {
        let range = bald_pe_write_plan::output_range(
            file.len(),
            prepared.outsecs[id.index()].file_off + offset,
            bytes.len(),
            "delayed imports",
        )?;
        file[range].copy_from_slice(bytes);
    }
    Ok(output.base_relocations)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_exception_sort_preserves_equal_rva_order_and_payloads() {
        fn check<const N: usize>() {
            let mut records: Vec<[u8; N]> = (0..32768u32)
                .map(|i| {
                    let mut record = [0xa5; N];
                    Le::put_at::<u32>(&mut record, 0, i.wrapping_mul(7919) % 8192);
                    Le::put_at::<u32>(&mut record, 4, i);
                    record
                })
                .collect();
            let mut expected = records.clone();
            expected.sort_by_key(|record| Le::get_at::<u32>(record, 0));
            let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
            bald_test_support_par::install(&pool, |par| sort_exception_records::<N>(par, records.as_flattened_mut()));
            assert_eq!(records, expected);
        }
        check::<8>();
        check::<12>();
    }
}
