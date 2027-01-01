use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
mod stripped;
use bald_codeview_type_stream::Stream;
use bald_pdb_model::{Contribution, Module, ModuleStream, OutputWriter, TypeSource, info_stream, injected, push32};
use bald_pdb_msf::msf;
use bald_pdb_msf_file::{
    prefix::{Batch, Head, Placed},
    write::write_msf_placed,
};
use bald_pdb_sections::sections;
use bald_pdb_source_names::SourceId;
use bald_pdb_symbols::{Named, build_module_stream_keyed, draft_module_stream, name_module_stream, symbols};
use bald_pdb_type_merge::types;
use bald_pdb_type_server::type_server;
use bald_pe_pdb_prepared::{PreparedTypes, TypeStream};
use bald_pe_pdb_rows::{ContributionRows, ModuleRows};
use std::sync::Arc;

use anyhow::{Context, Result, bail, ensure};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[cfg(test)]
const BLOCK: usize = 4096;
/// Module stream bytes between size hints: each hint starts the early map's
/// helpers on the new range.
const HINT_STEP: usize = 128 << 20;

#[derive(Default, Clone, Copy)]
pub struct BuildOptions<'a> {
    /// Per-module CodeView imports, empty when there are no cross-scope references.
    pub type_imports: &'a [Vec<bald_pdb_model::TypeImport>],
    /// Linker-defined publics, including when no input object has a module.
    pub publics: &'a [bald_pdb_model::PublicSymbol<'a>],
    pub incremental_inputs: Option<&'a FxHashSet<String>>,
    pub page_size: Option<u32>,
    /// Final image directory, used after the recorded and object-relative PDB paths.
    pub type_server_dir: Option<&'a std::path::Path>,
    pub type_server_inputs: &'a [([u8; 16], std::path::PathBuf)],
    pub ifcs: Option<&'a bald_pdb_type_server::ifc::Inputs>,
    /// The compiler PDB that this one replaces: keep its GUID if its types
    /// keep their indices, as link.exe does. Objects still name it.
    pub replaced_server: Option<&'a str>,
    /// Take the GUID from the PDB's contents, not as given.
    pub guid_of_contents: bool,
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
    /// The source files of modules that have their IDs.
    pub source_names: Option<&'a bald_pdb_source_names::Names>,
    /// Lends the file's start while the symbols' indexes are built.
    pub early: Option<&'a bald_pdb_model::EarlyOutput<'a>>,
}

/// What a PDB write reports beyond the file itself.
pub struct Written<'a> {
    /// The GUID in the file.
    pub guid: [u8; 16],
    /// Its age, if it kept the identity of the compiler PDB it replaces.
    pub kept_age: Option<u32>,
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
    pub crc_positions: Vec<[u32; 2]>,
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
    /// What the PDB was written from. Not taken, the exit frees it (`release`).
    pub streams: std::mem::ManuallyDrop<Option<Box<dyn Send + Sync>>>,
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

    let (mut placed_modules, mut placed_types) = (None, None);
    let merged = if let Some(prepared) = prepared {
        let (merged, streams, placed) =
            prepared.for_inputs(modules, options.type_server_dir, options.type_server_inputs, options.ifcs)?;
        (placed_types, placed_modules) = (streams, placed);
        merged
    } else {
        let sources: Vec<_> =
            modules.iter().map(|module| TypeSource { name: &module.name, types: module.types }).collect();
        types::merge_sources_with_ifc_timed(
            par,
            &sources,
            options.type_server_dir,
            options.type_server_inputs,
            options.ifcs,
            &Default::default(),
            None,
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
    let stream_limit = usize::from(u16::MAX) - 64;
    let drop_empty = (modules.len() + options.imports.len() >= stream_limit)
        .then(|| modules.iter().map(Module::is_debugless).collect::<Vec<_>>());
    let dropped = drop_empty.as_ref().map_or(0, |debugless| debugless.iter().filter(|&&d| d).count());
    if modules.len() - dropped + options.imports.len() >= stream_limit {
        bail!("too many COFF modules with debug information for a PDB");
    }
    // What module states record of modules goes as their streams are built.
    let recorded = options
        .incremental_inputs
        .map(|inputs| bald_pdb_incremental_state::state::recorded_modules(par, modules, inputs));
    let kept = options.replaced_server.and_then(|path| merged.kept_server(path));
    let ((type_count, type_bytes), all_ids) = match &placed_types {
        Some(streams) => (streams.types.size(), streams.ids.records()),
        None => ((merged.types.len(), merged.types.bytes.len()), &merged.ids),
    };
    let lens = [type_count, all_ids.len()];
    phase("pe-pdb-types");
    // Every stream's bytes take pages of their own, so their sum bounds the file.
    let types_size = type_bytes + all_ids.bytes.len();
    if let Some(hint) = options.size_hint {
        hint(par, types_size);
    }
    let extra_names: Vec<String> =
        options.injected_sources.iter().flat_map(|(name, _)| [name.clone(), injected::virtual_name(name)]).collect();
    let bald_pdb_name_table::Built { stream: names_stream, ids: name_ids, sources: source_ids } =
        bald_pdb_name_table::build(par, modules, &extra_names, options.source_names)?;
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
    let (server_maps, built): (_, Vec<Result<Named>>) = par.join(
        |par| {
            options.incremental_inputs.and_then(|_| bald_pdb_incremental_state::servers::encode(par, &merged, |_| true))
        },
        |par| {
            par.iter_mut(&mut *modules)
                .enumerate()
                .map_par(|par, (i, module)| {
                    let draft = module.draft.take().unwrap_or_else(|| {
                        let types = bald_pdb_symbols::ModuleTypes::new(&merged, i, options.type_imports);
                        draft_module_stream(par, module, types, all_ids)
                    });
                    let stream = draft
                        .and_then(|draft| name_module_stream(module, draft, &name_ids, &source_ids))
                        .with_context(|| format!("{}: writing PDB module", module.name));
                    module.release_stream_inputs();
                    if let (Some(hint), Ok(stream)) = (options.size_hint, &stream) {
                        let len = stream.stream.bytes.len();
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
    let mut built = built.into_iter().collect::<Result<Vec<_>>>()?;
    if let Some(batch) = &mut placed_modules {
        let words: Vec<_> = built.iter_mut().map(|named| std::mem::take(&mut named.words)).collect();
        batch.fill(par, &words, built.iter_mut().map(|named| std::mem::take(&mut named.in_file)).collect());
    }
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
    let placeholder = || {
        Ok(ModuleStream {
            bytes: vec![4, 0, 0, 0, 0, 0, 0, 0],
            symbols_size: 4,
            c13_size: 0,
            globals: Vec::new(),
            scan: None,
        })
    };
    let synthetic_streams =
        import_modules.iter().flat_map(|module| [None, Some(module)]).chain(linker.as_ref().map(Some)).map(|module| {
            match module {
                Some(module) => build_module_stream_keyed(par, module, &name_ids, &no_types, all_ids),
                None => placeholder(),
            }
        });
    let rows =
        ModuleRows::collect(built.len() + 1, built.into_iter().map(|named| Ok(named.stream)).chain(synthetic_streams))?;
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
    // The type streams' hashes and the section contributions need nothing of
    // the symbols' indexes, which leave workers idle where they are narrow.
    let (types, ids, mut first, made_hashes) = match placed_types {
        Some(mut streams) => {
            streams.number_hashes(par, hash_index, id_hash_index);
            (streams.types, streams.ids, Some(streams.batch), streams.hashes)
        }
        None => {
            let types = Stream::new(par, merged.types, hash_index)?;
            let ids = Stream::new(par, merged.ids, id_hash_index)?;
            (TypeStream::Memory(Arc::new(types)), Arc::new(ids), None, None)
        }
    };
    let page_size = options.page_size.map(|size| size as usize);
    // The modules' streams end with an empty list of global references.
    let first_rows: Vec<&[u8]> =
        [types.bytes(), ids.bytes()].into_iter().chain(rows.streams.iter().map(Vec::as_slice)).collect();
    if first.is_none() {
        let changing = |row| if row < 2 { 0 } else { 4 };
        first = Batch::first(&first_rows, changing, page_size, options.guid_of_contents)?;
    }
    // The records follow the modules. A file that took those takes these too.
    let last = placed_modules.as_ref().or(first.as_ref());
    let taken = placed_modules.as_ref().is_some_and(Batch::is_copied);
    let (mut hashed, mut placed, mut indexes) = (None, None, None);
    let mut streamed = false;
    let mut build = |out: Option<&dyn bald_pdb_model::OutputStream>| {
        // An error comes again below.
        let give = last.zip(out).map(|(last, out)| {
            move |_: &bald_par::Par, parts: &[Arc<Vec<u8>>]| {
                let Ok(batch) = last.following(parts.iter().map(|part| part.len()).sum()) else { return };
                let part = |at: usize, bytes: &Arc<Vec<u8>>, from: usize| {
                    let part = (bald_pdb_model::OutputBytes::Shared(bytes.clone()), from..bytes.len());
                    batch.stream_part(0, at + from, part, out);
                };
                match parts {
                    [publics] => part(0, publics, 0),
                    // The first part's last block had no place before.
                    [publics, others] => {
                        part(0, publics, last.whole_blocks(publics.len()));
                        part(publics.len(), others, 0);
                    }
                    _ => {}
                }
            }
        });
        let ready = give.as_ref().map(|give| give as &bald_pdb_symbol_indexes::RecordsReady<'_>);
        streamed = ready.is_some();
        indexes = Some(par.in_place_scope(|par, scope| {
            if made_hashes.is_none() {
                scope.spawn(|par, _| {
                    let types = |par: &bald_par::Par| match &types {
                        TypeStream::Memory(types) => types.hashes(par),
                        TypeStream::File { .. } => bail!("a PDB's types in the file have no hashes"),
                    };
                    hashed = Some(par.join(types, |par| ids.hashes(par)));
                });
            }
            scope.spawn(|par, _| {
                placed = Some(sections::headers(image).and_then(|headers| {
                    let linker = if linker.is_some() { options.linker_contributions } else { &[] };
                    Ok((ContributionRows::build(par, contributions, linker, &headers, rows.streams.len())?, headers))
                }));
            });
            rows.build_index(par, modules, options.publics, ready, phase)
        }));
    };
    match options.early.filter(|_| taken) {
        Some(early) => early(par, 0, &mut build),
        None => build(None),
    }
    let indexes = indexes.expect("an early output runs its callback")?;
    let records_batch = last.map(|last| last.following(indexes.records.len())).transpose()?.map(|mut batch| {
        let [publics, others] = indexes.records.kinds().map(|records| batch.digests_of(par, records));
        let digests = publics.then(others);
        if streamed {
            batch.copied(digests)
        } else {
            batch.digested(digests)
        }
        batch
    });
    let (type_hashes, id_hashes) = match (made_hashes, hashed) {
        (Some([types, ids]), _) => (types, ids),
        (None, hashed) => {
            let (types, ids) = hashed.expect("the scope waits for the type streams");
            (types?, ids?)
        }
    };
    let (contribution_rows, section_headers) = placed.expect("the scope waits for the contributions")?;
    let ModuleRows { streams: mut module_streams, symbols: sym_sizes, c13: c13_sizes, globals: module_globals, scans } =
        rows;
    drop((module_globals, scans));
    if let Some(hint) = options.size_hint {
        let index_bytes = indexes.globals.len() + indexes.publics.len() + indexes.records.len();
        hint(par, types_size + module_streams.iter().map(Vec::len).sum::<usize>() + index_bytes);
    }
    // Each module stream's global references, appended in parallel.
    // Of a stream placed already, only the rest is left to write.
    let module_head = |i: usize| match (&placed_modules, &first) {
        (Some(batch), _) => {
            if i < batch.rows() && !batch.is_copied() {
                batch.head(i)
            } else {
                0
            }
        }
        (None, Some(first)) => first.head(i + 2),
        (None, None) => 0,
    };
    let (tails, reference_bytes): (Vec<_>, Vec<_>) = par
        .iter_mut(&mut module_streams)
        .zip(&indexes.module_refs)
        .enumerate()
        .map(|(i, (stream, refs))| {
            // Replace the empty list the module stream was built with.
            ensure!(
                stream.len() >= 4 && stream[stream.len() - 4..] == [0; 4],
                "PDB module stream lacks its global-reference list"
            );
            // Of a module that has blocks already but is not copied to them,
            // the rest too.
            let mut stream = match module_head(i) {
                0 => std::mem::take(stream),
                head => stream[head..].to_vec(),
            };
            stream.truncate(stream.len() - 4);
            let size = refs.len().checked_mul(4).context("PDB global references overflow")?;
            push32(&mut stream, u32::try_from(size).map_err(|e| int_context(e, "PDB global references overflow"))?);
            for &offset in refs {
                push32(&mut stream, offset);
            }
            Ok((stream, size + 4))
        })
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .unzip();
    phase("pe-pdb-indexes");
    let module_count = module_streams.len();
    let rows = contribution_rows;
    let section_map = sections::map(&section_headers)?;
    let head = |row| first.as_ref().map_or(0, |first| first.head(row));
    let (type_stream, id_stream) = (types.after(head(0)), ids.bytes()[head(1)..].to_vec());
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
    let mut heads = vec![Head { stream: 2, batch: 0, row: 0 }, Head { stream: 4, batch: 0, row: 1 }];
    for (i, stream) in tails.into_iter().enumerate() {
        if streamless(i) {
            stream_indexes.push(None);
        } else {
            stream_indexes.push(Some(bald_pdb_dbi::ModuleStreamIndex::new(u16::try_from(streams.len())?)?));
            match &placed_modules {
                Some(batch) if i < batch.rows() => heads.push(Head { stream: streams.len(), batch: 1, row: i }),
                Some(_) => {}
                None => heads.push(Head { stream: streams.len(), batch: 0, row: i + 2 }),
            }
            streams.push(stream);
        }
    }
    streams.push(type_hashes);
    streams.push(id_hashes);
    let group = bald_pdb_dbi::IndexStreams::new(u16::try_from(streams.len())?)?;
    streams.push(indexes.globals);
    streams.push(indexes.publics);
    heads.push(Head { stream: streams.len(), batch: 1 + usize::from(placed_modules.is_some()), row: 0 });
    let installed = indexes.records.install(records_batch.as_ref().map_or(0, |batch| batch.head(0)), &mut streams);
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
    let found: Vec<Vec<&Contribution>> = (par.chunks(contributions, 1 << 14))
        .map(|chunk| {
            let mut last = None;
            chunk.iter().filter(|c| last.replace(c.module) != Some(c.module)).collect()
        })
        .collect();
    for c in found.into_iter().flatten() {
        firsts[c.module as usize].get_or_insert_with(|| sections::contribution(c));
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
    streams[3] = match options.source_names {
        Some(names) => {
            let lists: Vec<&[SourceId]> =
                (0..module_count).map(|i| modules.get(i).map_or(&[][..], |module| &module.source_ids)).collect();
            bald_pdb_dbi::dbi_stream_of_ids(par, machine, &dbi_modules, &dbi_extra, (names, &lists))?
        }
        None => bald_pdb_dbi::dbi_stream(par, machine, &dbi_modules, &dbi_extra)?,
    };
    let stripped_dbi =
        stripped_writer.is_some().then(|| stripped::dbi(machine, &dbi_modules, dbi_extra)).transpose()?;
    drop(dbi_modules);
    drop(section_map);
    let crc_positions = rows.crc_positions(&streams[3], options.incremental_inputs.is_some())?;
    let mut named = injected::add_keyed(options.injected_sources, &name_ids, &mut streams)?;
    let mut taken: FxHashSet<_> = named.iter().map(|(name, _)| name.clone()).collect();
    for (name, content) in options.named_streams {
        anyhow::ensure!(taken.insert(name.clone()), "Stream already exists: {name}");
        named.push((name.clone(), u32::try_from(streams.len())?));
        streams.push(content.clone());
    }
    if let Some(maps) = server_maps {
        let name = bald_pdb_incremental_state::servers::STREAM;
        anyhow::ensure!(named.iter().all(|(existing, _)| existing != name), "Stream already exists: {name}");
        named.push((name.to_owned(), u32::try_from(streams.len())?));
        streams.push(maps);
    }
    // A debugger matches the image by the DBI stream's age, a compiler or
    // the next link their objects by the information stream's: both rise.
    let (guid, kept_age) = kept.map_or((guid, None), |(guid, age)| (guid, Some(age.saturating_add(1))));
    streams[1] = info_stream(guid, &named)?;
    if let Some(age) = kept_age {
        Le::put_at::<u32>(&mut streams[1], 8, age);
        Le::put_at::<u32>(&mut streams[3], 8, age);
    }
    phase("pe-pdb-streams");
    let placed = first.zip(records_batch).map(|(first, records)| {
        // What the file has of the types' streams is newer than they are.
        let mut rows = if first.is_copied() { Vec::new() } else { vec![types.bytes(), ids.bytes()] };
        let modules = module_streams.iter().map(Vec::as_slice);
        let records = (records, installed.whole(&streams).into_iter().collect());
        let batches = match placed_modules {
            Some(batch) => {
                let modules = if batch.is_copied() { Vec::new() } else { modules.take(batch.rows()).collect() };
                vec![(first, rows), (batch, modules), records]
            }
            None => {
                rows.extend(modules);
                vec![(first, rows), records]
            }
        };
        Placed { batches, heads }
    });
    let hashed = options.guid_of_contents && kept_age.is_none();
    let guid = write_msf_placed(par, &streams, placed.as_ref(), page_size, hashed, writer)?.unwrap_or(guid);
    phase("pe-pdb-msf");
    if let (Some(writer), Some(dbi)) = (stripped_writer, stripped_dbi) {
        stripped::write(
            par,
            (guid, kept_age.unwrap_or(1)),
            modules,
            dbi,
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
    drop(placed);
    let written = (streams, installed, types, ids, module_streams);
    let mut streams = std::mem::ManuallyDrop::new(Some(Box::new(written) as Box<dyn Send + Sync>));
    if bald_execution::embedded() {
        streams.take();
    }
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
            streams,
        }),
        None => {
            release(maps);
            None
        }
    };
    release(name_ids);
    phase("pe-pdb-free-maps");
    Ok(Written { guid, kept_age, incremental, reference_bytes, warnings, crc_positions })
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
        reader.unaliased().ok()?;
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
    use bald_pe_pdb_prepared::prepare_types_with_servers;

    fn prepare_types<'a>(
        par: &bald_par::Par,
        sources: &[TypeSource<'a>],
        type_server_dir: Option<&std::path::Path>,
    ) -> Result<PreparedTypes<'a>> {
        prepare_types_with_servers(par, sources, type_server_dir, &[], None, &Default::default(), None)
    }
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
        for (len, offset) in [(3, 1), (4, usize::MAX)] {
            let module = Module {
                name: "object.o".to_string(),
                c13: vec![0; len],
                checksum_names: vec![(offset, "source.c".to_string())],
                sources: vec!["source.c".to_string()],
                ..Module::default()
            };
            let error = bald_test_support_par::par(|par| build_pdb(par, [0; 16], &mut [module])).unwrap_err();
            assert!(format!("{error:#}").contains("bad checksum-name patch"), "{error}");
        }
    }
}
