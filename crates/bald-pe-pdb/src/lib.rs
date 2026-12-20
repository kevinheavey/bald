use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_index::index;
mod stripped;
use bald_pdb_model::{
    Contribution, Module, ModuleStream, OutputWriter, TypeSource, info_stream, injected, names, push32,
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
const BLOCK: usize = 4096;
/// Module stream bytes between size hints: each hint starts the early map's
/// helpers on the new range.
const HINT_STEP: usize = 128 << 20;

/// The DBI orders both input and linker contributions, but the recorder
/// only patches input rows. Keep the permutation with its input prefix.
struct ContributionRows<'a> {
    bytes: Vec<u8>,
    order: Vec<u32>,
    inputs: &'a [Contribution],
}
impl<'a> ContributionRows<'a> {
    fn build(
        par: &bald_par::Par,
        inputs: &'a [Contribution],
        linker: &[Contribution],
        headers: &[u8],
        modules: usize,
    ) -> Result<Self> {
        let module = u16::try_from(modules.saturating_sub(1))?;
        let all: Vec<_> = inputs.iter().copied().chain(linker.iter().map(|c| Contribution { module, ..*c })).collect();
        let (bytes, order) = sections::contributions(par, &all, headers, modules)?;
        Ok(Self { bytes, order, inputs })
    }

    fn crc_positions(self, dbi: &[u8], recording: bool) -> Result<Vec<[usize; 2]>> {
        drop(self.bytes);
        if recording { bald_pdb_dbi::crc_positions(dbi, &self.order, self.inputs) } else { Ok(Vec::new()) }
    }
}

#[test]
fn linker_rows_do_not_steal_input_checksum_locations() {
    bald_test_support_par::par(|par| {
        let row =
            |offset| Contribution { module: 0, section: 1, offset, size: 1, characteristics: 0, data_crc: offset };
        let inputs = [row(8), row(1)];
        let mut headers = [0; 40];
        headers[8] = 16;
        let rows = ContributionRows::build(par, &inputs, &[row(4)], &headers, 2).unwrap();
        assert_eq!(rows.order, [1, 2, 0]);
        // Two empty module names occupy 68 bytes per DBI module record.
        let mut dbi = vec![0; 64 + 136];
        dbi[24] = 136;
        dbi.extend_from_slice(&rows.bytes);
        let length = dbi.len();
        let offsets = rows.crc_positions(&dbi, true).unwrap();
        assert_eq!(offsets, [[8, length - 88], [64, 0]]);
    });
}

/// Keep synthetic and ordinary module streams in the same output order.
/// The original object list can be shorter than every column here.
struct ModuleRows {
    streams: Vec<Vec<u8>>,
    symbols: Vec<u32>,
    c13: Vec<u32>,
    globals: Vec<Vec<u8>>,
}

impl ModuleRows {
    fn collect(capacity: usize, rows: impl Iterator<Item = Result<ModuleStream>>) -> Result<Self> {
        let mut result = Self {
            streams: Vec::with_capacity(capacity),
            symbols: Vec::with_capacity(capacity),
            c13: Vec::with_capacity(capacity),
            globals: Vec::with_capacity(capacity),
        };
        for row in rows {
            let row = row?;
            result.streams.push(row.bytes);
            result.symbols.push(row.symbols_size);
            result.c13.push(row.c13_size);
            result.globals.push(row.globals);
        }
        Ok(result)
    }

    fn build_index(
        &self,
        par: &bald_par::Par,
        modules: &[Module<'_>],
        publics: &[bald_pdb_model::PublicSymbol<'_>],
        phase: &mut dyn FnMut(&str),
    ) -> Result<index::Streams> {
        index::build(par, modules, publics, &self.streams, &self.symbols, &self.globals, phase)
    }
}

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
    /// Per-module CodeView imports, empty when there are no cross-scope references.
    pub type_imports: &'a [Vec<bald_pdb_model::TypeImport>],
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
    pub fn uses(&self, par: &bald_par::Par) -> bald_pdb_uses::uses::UseTables<Vec<u8>> {
        let types = bald_pdb_uses::uses::count_types(par, &self.maps, self.lens[0]);
        bald_pdb_uses::uses::encode_tables(par, self.guid, &types, &self.module_refs, self.names_ascii)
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
    // The DBI file info counts modules in 16 bits: objects, two per import
    // DLL and the linker's.
    if modules.len() + 2 * options.imports.len() >= usize::from(u16::MAX) {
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
    for module in modules.iter_mut() {
        for warning in std::mem::take(&mut module.warnings) {
            warnings.push(bald_pe_warning::Warning::Other(format!("{}: {warning}", module.name)));
        }
    }
    // Module streams share 16-bit stream indices with the fixed, index,
    // hash and named streams (a margin of 64); 0xffff is the invalid
    // stream-index sentinel. Past that, as lld-link, modules without symbols or lines
    // take no stream; below it, every object keeps one for incremental links.
    let debugless = |module: &Module<'_>| module.codeview_symbols.is_empty() && module.c13.is_empty();
    let stream_limit = usize::from(u16::MAX) - 64;
    let drop_empty = (modules.len() + options.imports.len() >= stream_limit)
        .then(|| modules.iter().map(debugless).collect::<Vec<_>>());
    let dropped = drop_empty.as_ref().map_or(0, |debugless| debugless.iter().filter(|&&d| d).count());
    if modules.len() - dropped + options.imports.len() >= stream_limit {
        bail!("too many COFF modules with debug information for a PDB");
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
                    let types = bald_pdb_symbols::ModuleTypes::new(&merged, i, options.type_imports);
                    let stream = build_module_stream_keyed(par, module, &name_ids, types, &merged.ids)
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
    let rows = ModuleRows::collect(built.len() + 1, built.into_iter().chain(synthetic_streams))?;
    phase("pe-pdb-modules");
    if let Some(hint) = options.size_hint {
        hint(par, types_size + rows.streams.iter().map(Vec::len).sum::<usize>());
    }

    // Fixed streams retain the conventional indices. Module streams begin at
    // seven, which keeps the named-stream map in stream 1 stable.
    let streamless = |i: usize| match drop_empty.as_ref().and_then(|debugless| debugless.get(i)) {
        Some(&debugless) => debugless,
        None => {
            i >= modules.len() && i < modules.len() + 2 * import_modules.len() && (i - modules.len()).is_multiple_of(2)
        }
    };
    let stream_count = rows.streams.len() - import_modules.len() - dropped;
    let hash_index = u16::try_from(7 + stream_count).map_err(|e| int_context(e, "too many PDB module streams"))?;
    let id_hash_index = hash_index.checked_add(1).context("too many PDB module streams")?;
    let indexes = rows.build_index(par, modules, options.publics, phase)?;
    let ModuleRows { streams: mut module_streams, symbols: sym_sizes, c13: c13_sizes, globals: module_globals } = rows;
    drop(module_globals);
    if let Some(hint) = options.size_hint {
        let index_bytes = indexes.globals.len() + indexes.publics.len() + indexes.records.bytes().len();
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
    let rows = ContributionRows::build(
        par,
        contributions,
        if linker.is_some() { options.linker_contributions } else { &[] },
        &section_headers,
        module_count,
    )?;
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
            stream_indexes.push(Some(bald_pdb_dbi::ModuleStreamIndex::new(u16::try_from(streams.len())?)?));
            streams.push(stream);
        }
    }
    streams.push(type_hashes);
    streams.push(id_hashes);
    let group = bald_pdb_dbi::IndexStreams::new(u16::try_from(streams.len())?)?;
    streams.push(indexes.globals);
    streams.push(indexes.publics);
    let installed = indexes.records.install(&mut streams);
    streams.push(section_headers);
    // x86 frame data, as lld-link's New FPO stream: by RVA, each frame
    // program a /names ID.
    let mut frames = Vec::new();
    for (frame, program) in modules.iter().flat_map(|module| &module.frame_data) {
        let id = name_ids.get(program.as_str()).context("FPO program not in /names")?;
        let mut frame = *frame;
        Le::put_at::<u32>(&mut frame, 20, id.get());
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

            bald_pdb_dbi::DbiModule {
                module_name,
                obj_name,
                stream: stream_indexes[i].map(|index| bald_pdb_dbi::ModuleStream {
                    index,
                    symbols_size: sym_sizes[i],
                    c13_size: c13_sizes[i],
                }),
                sources,
                first: firsts[i],
                ec_name: u32::from(linker.is_some() && i + 1 == module_count),
            }
        })
        .collect();
    let dbi_extra = bald_pdb_dbi::DbiExtra {
        indexes: group,
        section_contributions: &rows.bytes,
        section_map: &section_map,
        linker_pdb: options.linker.map(|environment| environment.pdb),
        new_fpo,
        old_fpo: old_fpo_index,
    };
    streams[3] = bald_pdb_dbi::dbi_stream(par, machine, &dbi_modules, &dbi_extra)?;
    let stripped_dbi =
        stripped_writer.is_some().then(|| stripped::dbi(machine, &dbi_modules, dbi_extra)).transpose()?;
    drop(dbi_modules);
    drop(section_map);
    let crc_positions = rows.crc_positions(&streams[3], options.incremental_inputs.is_some())?;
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
        stripped::write(
            par,
            guid,
            modules,
            &dbi,
            stripped::PublicStreams {
                records: installed.publics(&streams),
                index: &streams[usize::from(group.publics())],
                sections: &streams[usize::from(group.headers())],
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
type NameIds = FxHashMap<Box<str>, std::num::NonZeroU32>;

/// Both full and stripped tables start with the reserved empty string.
fn name_entry(name: &str, offset: std::num::NonZeroU32) -> names::Entry {
    names::Entry::new(&bald_input_file_name::restore(name.as_bytes()), offset)
}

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
        ids.insert(
            std::str::from_utf8(source)?.into(),
            std::num::NonZeroU32::new(id).context("invalid PDB name offset")?,
        );
        buffer.extend_from_slice(&bald_input_file_name::restore(source));
        buffer.push(0);
    }
    let entries = ids.iter().map(|(name, &id)| name_entry(name, id));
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
            if let Ok(Some(data)) = reader.stream(par, stream) {
                let len = data.len().min(32);
                let ranges = reader.ranges_from_end(stream, len, len).unwrap();
                let suffix = ranges.iter().flat_map(|&(offset, size)| &bytes[offset..offset + size]);
                assert!(suffix.eq(&data[data.len() - len..]));
                assert!(reader.ranges_from_end(stream, 0, 1).is_none());
            }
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
