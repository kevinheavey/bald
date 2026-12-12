use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_index::index;
mod stripped;
use bald_pdb_model::{
    Contribution, Module, ModuleStream, OutputWriter, TypeSource, hash_string_v1, info_stream, injected, names, push32,
};
use bald_pdb_msf::msf;
use bald_pdb_sections::sections;
use bald_pdb_symbols::{build_module_stream_keyed, symbols};
use bald_pdb_type_merge::types;
use bald_pdb_type_server::type_server;

use anyhow::{Context, Result, bail, ensure};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

#[cfg(test)]
use bald_pdb_msf_write::write::build_msf;
#[cfg(test)]
const BLOCK: usize = 4096;
/// Module stream bytes between size hints: each hint starts the early map's
/// helpers on the new range.
const HINT_STEP: usize = 128 << 20;

/// Type merging depends on input types and names, not output section addresses.
/// Retain the borrowed inputs so a later writer cannot accidentally apply these
/// maps to different modules or different CodeView storage.
pub struct PreparedTypes<'a> {
    sources: Vec<TypeSource<'a>>,
    type_server_dir: Option<std::path::PathBuf>,
    type_server_inputs: Vec<([u8; 16], std::path::PathBuf)>,
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    merged: bald_codeview_types::Merged,
}

impl PreparedTypes<'_> {
    /// What the merged type and ID records take in the PDB: a lower bound
    /// on its size, as every stream's bytes take pages of their own.
    pub fn stream_bytes(&self) -> usize {
        self.merged.types.bytes.len() + self.merged.ids.bytes.len()
    }
}

#[cfg(test)]
fn prepare_types<'a>(
    par: &bald_par::Par,
    sources: &[TypeSource<'a>],
    type_server_dir: Option<&std::path::Path>,
) -> Result<PreparedTypes<'a>> {
    prepare_types_with_servers(par, sources, type_server_dir, &[], None)
}
pub fn prepare_types_with_servers<'a>(
    par: &bald_par::Par,
    sources: &[TypeSource<'a>],
    type_server_dir: Option<&std::path::Path>,
    inputs: &[([u8; 16], std::path::PathBuf)],
    ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
) -> Result<PreparedTypes<'a>> {
    Ok(PreparedTypes {
        merged: types::merge_sources_with_ifc_timed(par, sources, type_server_dir, inputs, ifcs, &mut |_| {})?,
        ifcs,
        type_server_inputs: inputs.to_vec(),
        sources: sources.to_vec(),
        type_server_dir: type_server_dir.map(std::path::Path::to_owned),
    })
}

#[derive(Default, Clone, Copy)]
pub struct BuildOptions<'a> {
    /// Linker-defined publics, including when no input object has a module.
    pub publics: &'a [bald_pdb_model::PublicSymbol<'a>],
    pub incremental_inputs: Option<&'a rustc_hash::FxHashSet<String>>,
    pub page_size: Option<u32>,
    /// Final image directory, used after the recorded and object-relative PDB paths.
    pub type_server_dir: Option<&'a std::path::Path>,
    pub type_server_inputs: &'a [([u8; 16], std::path::PathBuf)],
    pub ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    pub injected_sources: &'a [(String, Vec<u8>)],
    /// lld-link's `/PDBSTREAM:name=file`: named streams of the files' bytes.
    pub named_streams: &'a [(String, Vec<u8>)],
    /// lld-link's `* Linker *` module, last, when given.
    pub linker: Option<bald_pdb_linker::Environment<'a>>,
    /// The linker module's contributions (their module is set) and its
    /// sections' `S_COFFGROUP`s.
    pub linker_contributions: &'a [Contribution],
    pub groups: &'a [bald_pdb_model::CoffGroup],
    /// Import thunks' modules, after the objects'.
    pub imports: &'a [bald_pdb_model::ImportModule],
    /// Told lower bounds on the file's size as its streams are built.
    pub size_hint: Option<&'a bald_pdb_model::SizeHint<'a>>,
}

/// What a PDB write reports beyond the file itself.
pub struct Written<'a> {
    /// For an incremental link, what patches need of the PDB.
    pub incremental: Option<Incremental<'a>>,
    /// Per module, the byte length of the global-reference list that ends its
    /// stream after the C13 lines.
    pub reference_bytes: Vec<usize>,
    /// lld-link's LNK4099 warnings: modules linked without their debug
    /// information, whose compiler PDB could not be used.
    pub warnings: Vec<bald_pe_warning::Warning>,
    /// For an incremental link, where each input contribution's data CRC
    /// lies in the DBI stream (`bald_pdb_dbi::crc_positions`).
    pub crc_positions: Vec<[usize; 2]>,
}

/// Build an x86-64 PDB fixture in memory with default options.
fn build_pdb(par: &bald_par::Par, guid: [u8; 16], modules: &mut [Module<'_>]) -> Result<Vec<u8>> {
    let mut output = Vec::new();
    write_pdb_with_prepared_types_timed(
        par,
        guid,
        0x8664,
        modules,
        &[],
        &[],
        BuildOptions::default(),
        None,
        &mut |_| {},
        &mut |size, populate| {
            output.resize(size, 0);
            populate(&mut output)
        },
        None,
    )?;
    Ok(output)
}

/// Write with optional types prepared from exactly these immutable modules.
/// Each module's stream inputs are released as its stream is built (see
/// `Module::release_stream_inputs`); write a PDB from a set of modules once.
/// What an incremental link records of its PDB for patches: each module's
/// type state and the use-count tables (`bald_pdb_uses`). Neither is in the
/// PDB, so they are worked out when asked: after the build is released, for
/// a link that is (`PeOptions::defer_incremental_record`).
pub struct Incremental<'a> {
    modules: Vec<bald_pdb_incremental_state::state::Recorded<'a>>,
    maps: Vec<bald_codeview_types::Map>,
    servers: Vec<Option<std::sync::Arc<bald_codeview_types::ServerFacts>>>,
    lens: [usize; 2],
    guid: [u8; 16],
    module_refs: Vec<Vec<u32>>,
    names_ascii: bool,
}

impl Incremental<'_> {
    /// Each module's state, empty for those patches do not change.
    pub fn states(&self, par: &bald_par::Par) -> Vec<Vec<u8>> {
        let maps =
            bald_pdb_incremental_state::state::Maps { maps: &self.maps, servers: &self.servers, lens: self.lens };
        bald_pdb_incremental_state::state::record_modules(par, &self.modules, maps)
    }

    /// The use-count tables: what re-placing patches retire by, for every
    /// incremental link, even one that records no module's type map
    /// (precompiled types, or no object recorded in detail).
    pub fn uses(&self, par: &bald_par::Par) -> [Vec<u8>; 2] {
        let types = bald_pdb_uses::uses::count_types(par, &self.maps, self.lens[0]);
        bald_pdb_uses::uses::encode(par, self.guid, &types, &self.module_refs, self.names_ascii)
    }
}

#[expect(clippy::too_many_arguments)]
pub fn write_pdb_with_prepared_types_timed<'a>(
    par: &bald_par::Par,
    guid: [u8; 16],
    machine: u16,
    modules: &mut [Module<'a>],
    image: &[u8],
    contributions: &[Contribution],
    options: BuildOptions<'_>,
    prepared: Option<PreparedTypes<'_>>,
    phase: &mut dyn FnMut(&str),
    writer: &mut OutputWriter<'_>,
    stripped_writer: Option<&mut OutputWriter<'_>>,
) -> Result<Written<'a>> {
    // Thirteen fixed/index/hash streams; 0xffff is the invalid stream-index sentinel.
    if modules.len() + 2 * options.imports.len() > usize::from(u16::MAX) - 13 {
        bail!("too many COFF modules for a PDB DBI stream");
    }

    let merged = if let Some(prepared) = prepared {
        ensure!(
            prepared.type_server_dir.as_deref() == options.type_server_dir
                && prepared.type_server_inputs == options.type_server_inputs
                && prepared.ifcs.map(std::ptr::from_ref) == options.ifcs.map(std::ptr::from_ref)
                && prepared.sources.len() == modules.len()
                && prepared.sources.iter().zip(modules.iter()).all(|(source, module)| {
                    source.name == module.name
                        && source.types.len() == module.types.len()
                        && std::ptr::eq(source.types.as_ptr(), module.types.as_ptr())
                }),
            "prepared PDB types do not match the module inputs"
        );
        prepared.merged
    } else {
        let sources: Vec<_> =
            modules.iter().map(|module| TypeSource { name: &module.name, types: module.types }).collect();
        types::merge_sources_with_ifc_timed(
            par,
            &sources,
            options.type_server_dir,
            options.type_server_inputs,
            options.ifcs,
            phase,
        )?
    };
    // A module whose compiler PDB is missing, unreadable or of another
    // build keeps its public symbols and contributions, as in lld-link,
    // but none of its debug information, whose indices name that PDB.
    let mut warnings = Vec::new();
    for (index, why) in &merged.unusable {
        let module = &mut modules[*index];
        warnings.push(bald_pe_warning::Warning::MissingDebug { module: module.name.to_string(), why: why.to_string() });
        module.drop_debug_info();
    }
    // What module states record of modules goes as their streams are built.
    let recorded = options
        .incremental_inputs
        .map(|inputs| bald_pdb_incremental_state::state::recorded_modules(par, modules, inputs));
    let lens = [merged.types.len(), merged.ids.len()];
    phase("pe-pdb-types");
    // Every stream's bytes take pages of their own, so their sum bounds the file.
    let types_size = merged.types.bytes.len() + merged.ids.bytes.len();
    if let Some(hint) = options.size_hint {
        hint(par, types_size);
    }
    let extra_names: Vec<String> =
        options.injected_sources.iter().flat_map(|(name, _)| [name.clone(), injected::virtual_name(name)]).collect();
    let (names_stream, name_ids) = build_names_with_extra(par, modules, &extra_names)?;
    phase("pe-pdb-names");
    // A module's relocated symbols and lines are read only to build its
    // stream. Release them as each stream is built, so a large link does not
    // hold its debug input, its module streams and the mapped PDB at once.
    // The type maps of compiler PDBs, which their modules' states share:
    // every one, as a patch may first edit any module naming one. Encoded
    // beside the module streams, which read the same maps.
    // The streams built so far add to the size hint as they come, a step at
    // a time, so the PDB's pages are faulted in while the rest are built.
    let built_bytes = std::sync::atomic::AtomicUsize::new(0);
    let (server_maps, built): (_, Vec<Result<ModuleStream>>) = par.join(
        |par| {
            options.incremental_inputs.and_then(|_| bald_pdb_incremental_state::servers::encode(par, &merged, |_| true))
        },
        |par| {
            par.iter_mut(&mut *modules)
                .enumerate()
                .map_par(|par, (i, module)| {
                    let stream = build_module_stream_keyed(par, module, &name_ids, &merged.maps[i], &merged.ids)
                        .with_context(|| format!("{}: writing PDB module", module.name));
                    module.release_stream_inputs();
                    if let (Some(hint), Ok(stream)) = (options.size_hint, &stream) {
                        let len = stream.bytes.len();
                        let after = built_bytes.fetch_add(len, std::sync::atomic::Ordering::Relaxed) + len;
                        if after / HINT_STEP != (after - len) / HINT_STEP {
                            hint(par, types_size + after);
                        }
                    }
                    stream
                })
                .collect()
        },
    );
    let modules = &*modules;
    // Import thunks' modules and the linker module have no types or lines
    // of their own. An import library's `<dll>` module has no stream: it
    // takes a placeholder here, which keeps module streams in module order
    // for the global index, and none in the file.
    let synthetic = |name: String, object: String, symbols: Vec<u8>| Module {
        name: name.clone(),
        dbi_name: Some((name, object)),
        codeview_symbols: vec![symbols],
        ..Module::default()
    };
    let import_modules = options
        .imports
        .iter()
        .map(|import| {
            Ok(synthetic(
                bald_pdb_linker::import_module_name(&import.dll),
                import.library.clone(),
                bald_pdb_linker::import_symbols(machine, import)?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let linker = options
        .linker
        .map(|environment| -> Result<Module<'_>> {
            Ok(synthetic(
                bald_pdb_linker::NAME.into(),
                String::new(),
                bald_pdb_linker::symbols(machine, &environment, image, options.groups)?,
            ))
        })
        .transpose()?;
    let no_types = bald_codeview_types::Map::embedded(Vec::new());
    let placeholder =
        || Ok(ModuleStream { bytes: vec![4, 0, 0, 0, 0, 0, 0, 0], symbols_size: 4, c13_size: 0, globals: Vec::new() });
    let synthetic_streams =
        import_modules.iter().flat_map(|module| [None, Some(module)]).chain(linker.as_ref().map(Some)).map(|module| {
            match module {
                Some(module) => build_module_stream_keyed(par, module, &name_ids, &no_types, &merged.ids),
                None => placeholder(),
            }
        });
    let mut module_streams = Vec::with_capacity(built.len() + 1);
    let mut sym_sizes = Vec::with_capacity(built.len() + 1);
    let mut c13_sizes = Vec::with_capacity(built.len() + 1);
    let mut module_globals = Vec::with_capacity(built.len() + 1);
    for stream in built.into_iter().chain(synthetic_streams) {
        let stream = stream?;
        module_streams.push(stream.bytes);
        sym_sizes.push(stream.symbols_size);
        c13_sizes.push(stream.c13_size);
        module_globals.push(stream.globals);
    }
    phase("pe-pdb-modules");
    if let Some(hint) = options.size_hint {
        hint(par, types_size + module_streams.iter().map(Vec::len).sum::<usize>());
    }

    // Fixed streams retain the conventional indices. Module streams begin at
    // seven, which keeps the named-stream map in stream 1 stable.
    let streamless = |i: usize| {
        i >= modules.len() && i < modules.len() + 2 * import_modules.len() && (i - modules.len()).is_multiple_of(2)
    };
    let stream_count = module_streams.len() - import_modules.len();
    let hash_index = u16::try_from(7 + stream_count).map_err(|e| int_context(e, "too many PDB module streams"))?;
    let id_hash_index = hash_index.checked_add(1).context("too many PDB module streams")?;
    let indexes = index::build(par, modules, options.publics, &module_streams, &sym_sizes, &module_globals, phase)?;
    drop(module_globals);
    if let Some(hint) = options.size_hint {
        let index_bytes = indexes.globals.len() + indexes.publics.len() + indexes.records.len();
        hint(par, types_size + module_streams.iter().map(Vec::len).sum::<usize>() + index_bytes);
    }
    // Each module stream's global references, appended in parallel.
    let reference_bytes = par
        .iter_mut(&mut module_streams)
        .zip(&indexes.module_refs)
        .map(|(stream, refs)| {
            // Replace the empty list the module stream was built with.
            ensure!(
                stream.len() >= 4 && stream[stream.len() - 4..] == [0; 4],
                "PDB module stream lacks its global-reference list"
            );
            stream.truncate(stream.len() - 4);
            let size = refs.len().checked_mul(4).context("PDB global references overflow")?;
            push32(stream, u32::try_from(size).map_err(|e| int_context(e, "PDB global references overflow"))?);
            for &offset in refs {
                push32(stream, offset);
            }
            Ok(size + 4)
        })
        .collect::<Result<Vec<_>>>()?;
    phase("pe-pdb-indexes");
    let section_headers = sections::headers(image)?;
    let module_count = module_streams.len();
    let linker_index = u16::try_from(module_count.saturating_sub(1))?;
    let all_contributions: Vec<Contribution> = contributions
        .iter()
        .copied()
        .chain(
            options
                .linker_contributions
                .iter()
                .filter(|_| linker.is_some())
                .map(|c| Contribution { module: linker_index, ..*c }),
        )
        .collect();
    let (section_contributions, order) =
        sections::contributions(par, &all_contributions, &section_headers, module_count)?;
    drop(all_contributions);
    let section_map = sections::map(&section_headers)?;
    let (type_stream, type_hashes) = bald_codeview_types::stream(par, merged.types, hash_index)?;
    let (id_stream, id_hashes) = bald_codeview_types::stream(par, merged.ids, id_hash_index)?;
    let mut streams = vec![
        Vec::new(),
        Vec::new(), // named streams are assigned after all payloads exist.
        type_stream,
        Vec::new(), // DBI is filled once module stream indices are known.
        id_stream,
        Vec::new(), // /LinkInfo
        names_stream,
    ];
    let mut stream_indexes = Vec::with_capacity(module_count);
    for (i, stream) in module_streams.into_iter().enumerate() {
        if streamless(i) {
            stream_indexes.push(None);
        } else {
            stream_indexes.push(Some(u16::try_from(streams.len())?));
            streams.push(stream);
        }
    }
    streams.push(type_hashes);
    streams.push(id_hashes);
    let global_index = u16::try_from(streams.len())?;
    streams.push(indexes.globals);
    streams.push(indexes.publics);
    streams.push(indexes.records);
    streams.push(section_headers);
    // x86 frame data, as lld-link's New FPO stream: by RVA, each frame
    // program a /names ID.
    let mut frames = Vec::new();
    for (frame, program) in modules.iter().flat_map(|module| &module.frame_data) {
        let id = name_ids.get(program.as_str()).context("FPO program not in /names")?;
        let mut frame = *frame;
        Le::put_at::<u32>(&mut frame, 20, *id);
        frames.push(frame);
    }
    frames.sort_by_key(|frame| u32::from_le_bytes([frame[0], frame[1], frame[2], frame[3]]));
    let new_fpo = (!frames.is_empty()).then(|| u16::try_from(streams.len())).transpose()?;
    if new_fpo.is_some() {
        streams.push(frames.concat());
    }
    // And `.debug$F` FPO records, in input order.
    let old_fpo: Vec<u8> = modules.iter().flat_map(|module| module.old_fpo.iter().copied()).collect();
    let old_fpo_index = (!old_fpo.is_empty()).then(|| u16::try_from(streams.len())).transpose()?;
    if old_fpo_index.is_some() {
        streams.push(old_fpo);
    }
    // Each module's first contribution: an object's first in input order;
    // an import module's, its last thunk, as lld-link sets it.
    let mut firsts = vec![None; module_count];
    for c in contributions {
        firsts[c.module as usize].get_or_insert(sections::contribution(c));
    }
    let names: Vec<(String, String)> = import_modules
        .iter()
        .zip(options.imports)
        .flat_map(|(module, import)| {
            [(import.dll.clone(), import.library.clone()), module.dbi_name.clone().unwrap_or_default()]
        })
        .collect();
    for (k, import) in options.imports.iter().enumerate() {
        let at = modules.len() + 2 * k;
        firsts[at] = Some(bald_pdb_dbi::NO_CONTRIBUTION);
        firsts[at + 1] = import.thunks.last().map(|thunk| {
            sections::contribution(&Contribution {
                module: (at + 1) as u16,
                section: thunk.section,
                offset: thunk.offset,
                size: u32::from(thunk.size),
                characteristics: import.characteristics,
                data_crc: 0,
            })
        });
    }
    if linker.is_some() {
        firsts[module_count - 1] = Some(bald_pdb_dbi::NO_CONTRIBUTION);
    }
    let dbi_modules: Vec<bald_pdb_dbi::DbiModule<'_>> = (0..module_count)
        .map(|i| {
            let (module_name, obj_name, sources): (&str, &str, &[String]) = if let Some(module) = modules.get(i) {
                let (m, o) = module.dbi_name.as_ref().map_or((&module.name, &module.name), |(m, o)| (m, o));
                (m, o, &module.sources)
            } else if let Some((m, o)) = names.get(i - modules.len()) {
                (m, o, &[])
            } else {
                (bald_pdb_linker::NAME, "", &[])
            };
            let streamless = stream_indexes[i].is_none();
            bald_pdb_dbi::DbiModule {
                module_name,
                obj_name,
                stream: stream_indexes[i],
                symbols_size: if streamless { 0 } else { sym_sizes[i] },
                c13_size: if streamless { 0 } else { c13_sizes[i] },
                sources,
                first: firsts[i],
                ec_name: u32::from(linker.is_some() && i + 1 == module_count),
            }
        })
        .collect();
    let dbi_extra = bald_pdb_dbi::DbiExtra {
        global_index,
        section_contributions: &section_contributions,
        section_map: &section_map,
        linker_pdb: options.linker.map(|environment| environment.pdb),
        new_fpo,
        old_fpo: old_fpo_index,
    };
    streams[3] = bald_pdb_dbi::dbi_stream(par, machine, &dbi_modules, &dbi_extra)?;
    let stripped_dbi =
        stripped_writer.is_some().then(|| stripped::dbi(machine, &dbi_modules, dbi_extra)).transpose()?;
    drop(dbi_modules);
    drop(section_contributions);
    drop(section_map);
    let crc_positions = if options.incremental_inputs.is_some() {
        bald_pdb_dbi::crc_positions(&streams[3], &order, contributions)?
    } else {
        Vec::new()
    };
    drop(order);
    let mut named = injected::add_keyed(options.injected_sources, &name_ids, &mut streams)?;
    for (name, content) in options.named_streams {
        anyhow::ensure!(named.iter().all(|(existing, _)| existing != name), "Stream already exists: {name}");
        named.push((name.clone(), u32::try_from(streams.len())?));
        streams.push(content.clone());
    }
    if let Some(maps) = server_maps {
        let name = bald_pdb_incremental_state::servers::STREAM;
        anyhow::ensure!(named.iter().all(|(existing, _)| existing != name), "Stream already exists: {name}");
        named.push((name.to_owned(), u32::try_from(streams.len())?));
        streams.push(maps);
    }
    streams[1] = info_stream(guid, &named)?;
    phase("pe-pdb-streams");
    let page_size = options.page_size.map(|size| size as usize);
    bald_pdb_msf_write::write::write_msf(par, &streams, page_size, writer)?;
    phase("pe-pdb-msf");
    if let (Some(writer), Some(dbi)) = (stripped_writer, stripped_dbi) {
        let global = usize::from(global_index);
        stripped::write(
            par,
            guid,
            modules,
            &dbi,
            stripped::PublicStreams {
                records: &streams[global + 2][..indexes.public_record_bytes],
                index: &streams[global + 1],
                sections: &streams[global + 3],
                new_fpo: new_fpo.map(|i| streams[usize::from(i)].as_slice()),
                old_fpo: old_fpo_index.map(|i| streams[usize::from(i)].as_slice()),
            },
            &name_ids,
            page_size,
            writer,
        )?;
        phase("pe-pdb-stripped-msf");
    }
    release(streams);
    phase("pe-pdb-free-streams");
    let (maps, servers) = (merged.maps, merged.servers);
    let incremental = match recorded {
        Some(modules) => Some(Incremental {
            modules,
            maps,
            servers,
            lens,
            guid,
            module_refs: indexes.module_refs,
            names_ascii: indexes.names_ascii,
        }),
        None => {
            release(maps);
            None
        }
    };
    release(name_ids);
    phase("pe-pdb-free-maps");
    Ok(Written { incremental, reference_bytes, warnings, crc_positions })
}

/// Free what the PDB no longer needs. A command-line link exits soon after,
/// and its exit releases these buffers far faster than freeing them now
/// (Blender's streams: 25-30 ms of VirtualFree on the critical path). A link
/// inside a host process frees them.
fn release<T>(value: T) {
    if bald_execution::embedded() {
        drop(value);
    } else {
        std::mem::forget(value);
    }
}

/// Each /names string's ID. Its keys are owned, so modules can release
/// their symbols while the names are still being looked up.
type NameIds = FxHashMap<Box<str>, u32>;

/// The /names stream and its IDs.
fn build_names_with_extra(par: &bald_par::Par, modules: &[Module<'_>], extra: &[String]) -> Result<(Vec<u8>, NameIds)> {
    // Every name in order, hashed in parallel: millions for a large link,
    // mostly repeats, found in parallel too (serially, 114 ms of Chromium's).
    fn hashed(name: &String) -> (u64, &[u8]) {
        let mut hasher = rustc_hash::FxHasher::default();
        std::hash::Hash::hash(name.as_bytes(), &mut hasher);
        (std::hash::Hasher::finish(&hasher), name.as_bytes())
    }
    let mut candidates: Vec<(u64, &[u8])> = par
        .iter(modules)
        .flat_map_iter(|module| {
            (module.sources.iter())
                .chain(module.symbol_names.iter().map(|(_, _, name)| name))
                .chain(module.frame_data.iter().map(|(_, program)| program))
                .map(hashed)
        })
        .collect();
    candidates.extend(extra.iter().map(hashed));
    let first = index::first_occurrences(par, &candidates);
    let mut ids = NameIds::default();
    let mut buffer = vec![0u8];
    for (at, &(_, source)) in candidates.iter().enumerate() {
        if first[at] as usize != at {
            continue;
        }
        let id = u32::try_from(buffer.len()).map_err(|e| int_context(e, "PDB name table exceeds 4 GiB"))?;
        ids.insert(std::str::from_utf8(source)?.into(), id);
        buffer.extend_from_slice(&bald_input_file_name::restore(source));
        buffer.push(0);
    }
    let entries = ids.iter().map(|(name, &id)| (hash_string_v1(&bald_input_file_name::restore(name.as_bytes())), id));
    let out = names::encode(&buffer, entries)?;
    Ok((out, ids))
}

/// The GUID of the compiler PDB an object's types name (LF_TYPESERVER2), if
/// they name one.
pub fn type_server_guid(types: &[u8]) -> Option<[u8; 16]> {
    type_server::Dependency::parse(types).ok().flatten().map(|dependency| dependency.guid)
}

/// Candidate compiler PDB paths in the exact order used by type merging.
pub fn type_server_search_paths(
    types: &[u8],
    module: &str,
    output_dir: Option<&std::path::Path>,
) -> anyhow::Result<Vec<std::path::PathBuf>> {
    Ok(type_server::Dependency::parse(types)?.map_or_else(Vec::new, |d| d.search_paths(module, output_dir)))
}

/// Parser entry point used by the coverage-guided fuzz workspace.
#[doc(hidden)]
pub fn fuzz_decoders(par: &bald_par::Par, data: &[u8]) {
    bald_codeview_types::fuzz_decoders(data);
    let _ = type_server::Dependency::parse(data);

    let module = Module { name: "fuzz.obj".to_owned(), codeview_symbols: vec![data.to_vec()], ..Module::default() };
    let _ = symbols::append(
        par,
        &mut Vec::new(),
        &mut Vec::new(),
        &module,
        &FxHashMap::<&str, u32>::default(),
        &bald_codeview_types::Map::default(),
        &bald_codeview_types::Records::default(),
    );
    exercise_msf(par, data);

    fn exercise_msf(par: &bald_par::Par, bytes: &[u8]) {
        let Ok(reader) = msf::Reader::new(bytes) else {
            return;
        };
        let _ = reader.info_guid_offset();
        let _ = reader.unaliased();
        for stream in 0..16 {
            let _ = reader.stream(par, stream);
            let _ = reader.ranges_from_end(stream, 0, bytes.len().min(32));
        }
    }

    // Built outside the cell: building a PDB runs parallel work, which must
    // not run inside an initializer others wait on. Racing callers each
    // build the same bytes; the first stored wins.
    static MINIMAL: bald_par::Once<Vec<u8>> = bald_par::Once::new();
    if MINIMAL.get().is_none() {
        let _ = MINIMAL.set(build_pdb(par, [0x5a; 16], &mut []).expect("empty PDB"));
    }
    let mut mutated = MINIMAL.wait().clone();
    for mutation in data.as_chunks::<3>().0 {
        let offset = usize::from(u16::from_le_bytes([mutation[0], mutation[1]])) % mutated.len();
        mutated[offset] ^= mutation[2];
    }
    exercise_msf(par, &mutated);
}

/// Checked, nonaliasing mapping used only for fixed-size PDB patches.
pub struct PatchReader<'a>(msf::Reader<'a>);
impl<'a> PatchReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Option<Self> {
        let reader = msf::Reader::new(bytes).ok()?;
        reader.unaliased()?;
        Some(Self(reader))
    }
    pub fn guid_offset(&self) -> Option<usize> {
        self.0.info_guid_offset()
    }
    pub fn ranges_from_end(&self, stream: usize, from_end: usize, len: usize) -> Option<Vec<(usize, usize)>> {
        self.0.ranges_from_end(stream, from_end, len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_pdb_model::PublicSymbol;

    #[test]
    fn prepared_types_preserve_pdb_bytes_and_reject_different_inputs() {
        bald_test_support_par::par(|par| {
            // Two modules share a pointer type, exercising the per-module index maps.
            let types = [4, 0, 0, 0, 10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0];
            // Writing releases each module's symbols, so each write gets its own.
            let make = || -> Vec<_> {
                ["first.obj", "second.obj"]
                    .into_iter()
                    .map(|name| Module {
                        name: name.to_owned(),
                        types: &types,
                        codeview_symbols: vec![vec![10, 0, 8, 17, 0, 16, 0, 0, b'T', 0, 0, 0]],
                        ..Module::default()
                    })
                    .collect()
            };
            let sources =
                [TypeSource { name: "first.obj", types: &types }, TypeSource { name: "second.obj", types: &types }];
            let write = |modules: &mut [Module<'_>], options: BuildOptions<'_>| {
                let mut bytes = Vec::new();
                write_pdb_with_prepared_types_timed(
                    par,
                    [0x5a; 16],
                    0x8664,
                    modules,
                    &[],
                    &[],
                    options,
                    Some(prepare_types(par, &sources, None)?),
                    &mut |_| {},
                    &mut |size, populate| {
                        bytes.resize(size, 0);
                        populate(&mut bytes)
                    },
                    None,
                )?;
                Ok::<_, anyhow::Error>(bytes)
            };
            assert_eq!(
                write(&mut make(), BuildOptions::default()).unwrap(),
                build_pdb(par, [0x5a; 16], &mut make()).unwrap(),
            );
            // The remaining writes fail before any module stream is built.
            let mut modules = make();
            assert!(write(&mut modules[..1], BuildOptions::default()).is_err());
            modules.swap(0, 1);
            assert!(write(&mut modules, BuildOptions::default()).is_err());
            modules.swap(0, 1);
            let other_storage = types.to_vec();
            modules[0].types = &other_storage;
            assert!(write(&mut modules, BuildOptions::default()).is_err());
            modules[0].types = &types;
            assert!(
                write(
                    &mut modules,
                    BuildOptions {
                        type_server_dir: Some(std::path::Path::new("different")),
                        ..BuildOptions::default()
                    }
                )
                .is_err()
            );
        })
    }

    #[test]
    fn large_msf_preserves_streams_and_free_page_maps() {
        bald_test_support_par::par(|par| {
            // Cross both the first reserved FPM interval (16 MiB) and the
            // capacity of one FPM page (128 MiB). Every payload page is distinct.
            let mut stream = vec![0xa5; 129 * 1024 * 1024 + 17];
            for (i, page) in stream.chunks_mut(BLOCK).enumerate() {
                Le::put_at(page, 0, i as u32);
            }
            let pdb = build_msf(par, &[stream.clone()]).unwrap();
            let read = |at| Le::get_at::<u32>(&pdb, at) as usize;
            let count = read(40);
            let directory_size = read(44);
            let mut directory = Vec::new();
            for i in 0..directory_size.div_ceil(BLOCK) {
                let block = read(read(52) * BLOCK + i * 4);
                assert!(!matches!(block % BLOCK, 1 | 2));
                directory.extend_from_slice(&pdb[block * BLOCK..(block + 1) * BLOCK]);
            }
            let dir = |at| Le::get_at::<u32>(&directory, at) as usize;
            assert_eq!(dir(0), 1);
            assert_eq!(dir(4), stream.len());
            for (i, expected) in stream.chunks(BLOCK).enumerate() {
                let block = dir(8 + 4 * i);
                assert!(!matches!(block % BLOCK, 1 | 2));
                assert_eq!(&pdb[block * BLOCK..block * BLOCK + expected.len()], expected);
            }
            // Read each FPM as a discontiguous bit stream, like an MSF reader.
            for slot in [1, 2] {
                for bit in 0..count.next_multiple_of(BLOCK * 8) {
                    let page = slot + (bit / (BLOCK * 8)) * BLOCK;
                    let value = pdb[page * BLOCK + (bit % (BLOCK * 8)) / 8] & (1 << (bit % 8));
                    assert_eq!(value == 0, bit < count, "allocation bit {bit}");
                }
            }
        })
    }

    #[test]
    fn empty_pdb_is_a_block_aligned_msf_file() {
        bald_test_support_par::par(|par| {
            let pdb = build_pdb(par, [0x5a; 16], &mut []).expect("empty PDB");
            assert!(pdb.starts_with(b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"));
            assert!(pdb.len().is_multiple_of(BLOCK));
            assert_eq!(Le::get_at::<u32>(&pdb, 32), u32::try_from(BLOCK).unwrap());
        })
    }

    #[test]
    fn truncates_public_names_past_the_record_limit() {
        bald_test_support_par::par(|par| {
            let name = vec![b'x'; usize::from(u16::MAX)];
            let module = Module {
                name: "object.o".to_string(),
                symbols: vec![PublicSymbol { name: &name, section: 1, offset: 0, function: true }],
                ..Module::default()
            };
            // lld-link's S_PUB32 holds the name's first 65265 bytes: a record of
            // 0xFF00 bytes, its length field 0xFEFE.
            let pdb = build_pdb(par, [0; 16], &mut [module]).unwrap();
            let record = [0xfe, 0xfe, 0x0e, 0x11, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0];
            let at = pdb.windows(14).position(|w| w == record).unwrap();
            assert!(pdb[at + 14..at + 14 + 65265].iter().all(|&b| b == b'x'));
            assert_eq!(pdb[at + 14 + 65265], 0);
        })
    }

    #[test]
    fn rejects_checksum_patches_outside_the_module_stream() {
        bald_test_support_par::par(|par| {
            let module = Module {
                name: "object.o".to_string(),
                c13: vec![0; 3],
                checksum_names: vec![(1, "source.c".to_string())],
                sources: vec!["source.c".to_string()],
                ..Module::default()
            };
            let error = build_pdb(par, [0; 16], &mut [module]).unwrap_err();
            assert!(format!("{error:#}").contains("bad checksum-name patch"), "{error}");
        })
    }

    #[test]
    fn rejects_overflowing_checksum_patch_offsets() {
        bald_test_support_par::par(|par| {
            let module = Module {
                name: "object.o".to_string(),
                c13: vec![0; 4],
                checksum_names: vec![(usize::MAX, "source.c".to_string())],
                sources: vec!["source.c".to_string()],
                ..Module::default()
            };
            let error = build_pdb(par, [0; 16], &mut [module]).unwrap_err();
            assert!(format!("{error:#}").contains("bad checksum-name patch"), "{error}");
        })
    }
}
