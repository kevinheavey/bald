use bald_binary_read::endian::{ByteOrder, Le};
pub mod reindex;
use bald_codeview_incremental::stable::{StableRecord, stable_graph_records};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_incremental_linker::modules as linker_modules;
use bald_pdb_incremental_servers as servers;
use reindex::Reindex;

use crate::{
    Module,
    types::{self, FIRST, Index, Map, Space, u16_at, u32_at},
};
use anyhow::{Context, Result, ensure};
use bald_pdb_globals::globals::{GlobalsHash, PublicAliases, replace_procedures};
use bald_pdb_incremental_edits::edits::{retire_definitions, retire_source_lines, same_types, type_digest};
use bald_pdb_incremental_state::state::{
    History, State, names, position, rebuild_graph, serialize_state, state, supersede,
};
use bald_pdb_model::PublicSymbol;
use bald_pdb_msf::msf::Rewrite;
use bald_pdb_uses::uses::Uses;
use std::collections::BTreeMap;

pub struct Change<'a> {
    pub module: usize,
    pub input: Module<'a>,
    pub state: &'a [u8],
    /// (section, offset, old size, new size), for retained image contributions.
    pub sizes: Vec<bald_pdb_model::Resize>,
    /// (section, offset, size, data CRC), for retained image contributions
    /// whose bytes may have changed.
    pub data_crcs: Vec<bald_pdb_model::UpdateCrc>,
    /// For a module laid out again: all its contributions, which replace its
    /// old ones, and its procedure references may change.
    pub contributions: Option<Vec<bald_pdb_model::Contribution>>,
    /// Public symbols the patch defines anew, replacing any of the same
    /// name.
    pub publics: Vec<bald_pdb_model::PublicSymbol<'a>>,
    /// Names whose public symbols go: the module no longer defines them.
    pub retired: Option<bald_pdb_globals::globals::Retired<'a>>,
}
/// Reuses module streams and indexes, repairing type indices when needed.
/// Global record identities, source tables and public RVAs must remain stable.
pub struct Update {
    pub reindex: Option<Reindex>,
    pub states: Vec<(usize, Vec<u8>)>,
    pub repacked: bool,
    pub writes: Vec<(usize, Vec<u8>)>,
    pub len: usize,
    /// A re-placing patch's writes to the use-count tables.
    pub uses: Option<bald_pdb_uses::uses::UseTables<bald_pdb_uses::uses::FileWrites>>,
}
/// A re-placing patch's use-count tables and edits of the linker's records.
#[derive(Default)]
pub struct Replacing<'a> {
    pub uses: Option<bald_pdb_uses::uses::UseTables<&'a [u8]>>,
    pub linker: bald_pdb_incremental_linker::LinkerEdits,
    pub jumps: bald_pdb_incremental_jumps::Jumps<'a>,
    /// Sections whose kept modules' contributions moved (the re-sorted
    /// exception table's, a reflowed CRT table's): each one's number, and
    /// (old offset, new offset) pairs sorted by old offset.
    pub moved: Vec<(u16, Vec<(u32, u32)>)>,
    /// The compiler PDBs (`/Zi`) that changed, by the path the full link
    /// read them at, and their new bytes.
    pub servers: Vec<(&'a str, &'a [u8])>,
}
/// `pdb` is the PDB's bytes, and the file they map, if any: large streams
/// are read from it rather than through the map.
pub fn prepare(
    par: &bald_par::Par,
    pdb: (&[u8], Option<&std::fs::File>),
    guid: [u8; 16],
    changes: &[Change<'_>],
    page_size: Option<u32>,
    replacing: Replacing<'_>,
    phase: &mut dyn FnMut(&str),
) -> Result<Update, String> {
    prepare_with_aliases(par, pdb, guid, changes, None, page_size, replacing, None, phase)
        .map_err(|error| format!("{error:#}"))
}

/// As `prepare`, with an optional updated section table and public alias bindings.
#[expect(clippy::too_many_arguments, reason = "prepare with public alias bindings")]
pub fn prepare_with_aliases(
    par: &bald_par::Par,
    (bytes, file): (&[u8], Option<&std::fs::File>),
    guid: [u8; 16],
    changes: &[Change<'_>],
    sections: Option<bald_pdb_incremental_edits::sections::Sections<'_>>,
    page_size: Option<u32>,
    Replacing { uses, linker: mut edits, jumps, moved, servers: changed_servers }: Replacing<'_>,
    aliases: Option<PublicAliases<'_>>,
    phase: &mut dyn FnMut(&str),
) -> Result<Update> {
    let reader = crate::msf::Reader::new(bytes)?;
    let reader = match file {
        Some(file) => reader.with_file(file),
        None => reader,
    };
    reader.unaliased().context("aliased MSF")?;
    let stream = |i| reader.stream(par, i)?.context("missing PDB stream");
    // The streams a patch appends to (types, ids, global symbols) are read
    // with room to grow, so appending does not copy them whole.
    let spare = |size: usize| size / 16 + (1 << 20);
    let mut streams = BTreeMap::new();
    let mut states = changes
        .iter()
        .map(|c| match c.state {
            // A re-placed module may start from nothing: its graph is appended.
            [] if c.contributions.is_some() => Ok(State {
                types: &[],
                names: std::borrow::Cow::Borrowed(&[]),
                fresh: true,
                map: Map::default(),
                owned: Vec::new(),
                before: [0; 2],
                after: [0; 2],
                total: [0; 2],
                can_change_types: true,
                history: None,
                server: None,
            }),
            bytes => state(bytes).context("bad module cache"),
        })
        .collect::<Result<Vec<_>>>()?;
    phase("pe-patch-type-state");
    // A module's compiler-PDB reference changes as the PDB grows; only new
    // records there change the TPI (`servers::load`).
    let inputs: Vec<&[u8]> = changes.iter().map(|c| c.input.types).collect();
    let loaded = servers::load(par, (&reader, &stream(1)?), &inputs, &states, &changed_servers)?;
    let types_changed = changes.iter().zip(&states).any(|(c, s)| {
        s.server.is_none() && !servers::names_server(c.input.types) && !same_types(s.types, c.input.types)
    }) || loaded.as_ref().is_some_and(|loaded| loaded.types_grow);
    let mut hash_streams = [0; 2];
    // Each type stream's hash stream, read once: its block offsets index the
    // records in parallel, and appended records keep its old hashes.
    let mut old_hashes: [Option<Vec<u8>>; 2] = [None, None];
    let tpi = if types_changed {
        let bytes = reader.stream_reserving(par, 2, spare)?.context("missing PDB stream")?;
        hash_streams[0] = u16_at(&bytes, 20)?;
        let hashes = stream(usize::from(hash_streams[0]))?;
        phase("pe-patch-tpi-gather");
        let records = bald_pdb_type_index::records(par, bytes, &hashes)?;
        old_hashes[0] = Some(hashes);
        records
    } else {
        types::Records::default()
    };
    phase("pe-patch-tpi-index");
    let ipi = reader.stream_reserving(par, 4, spare)?.context("missing PDB stream")?;
    hash_streams[1] = u16_at(&ipi, 20)?;
    let ipi_hashes = stream(usize::from(hash_streams[1]))?;
    let mut types = [tpi, bald_pdb_type_index::records(par, ipi, &ipi_hashes)?];
    old_hashes[1] = Some(ipi_hashes);
    let before = [types[0].len(), types[1].len()];
    let mut appended = false;
    phase("pe-patch-type-read");
    let mut new_states = Vec::new();
    let mut reindexed = None;
    let mut changed_spaces = [false; 2];
    let replacing = changes.iter().any(|c| c.contributions.is_some());
    let graphs: Vec<_> = changes
        .iter()
        .zip(&states)
        .map(|(c, s)| {
            // A re-placing patch extends /names with what modules need.
            ensure!(s.fresh || replacing || names(&c.input) == *s.names, "module names changed");
            let same = same_types(s.types, c.input.types);
            ensure!(same || s.can_change_types || replacing, "type allocation proof retired");
            Ok(match (same, replacing) {
                (true, _) => None,
                // A re-placing patch appends the graph: no records to match.
                (false, true) => Some(Ok(Vec::new())),
                (false, false) => Some(stable_graph_records(s.types, c.input.types, &s.map)),
            })
        })
        .collect::<Result<_>>()?;
    // A re-placing patch moves the edited modules' use counts, and retires
    // what no module uses any more (`bald_pdb_uses`).
    let info = stream(1)?;
    let mut uses =
        uses.filter(|_| replacing).and_then(|tables| Uses::decode(tables.types(), tables.globals(), info.get(12..28)?));
    ensure!(!replacing || uses.is_some(), "the PDB records no use counts");
    ensure!(
        replacing || (changed_servers.is_empty() && states.iter().all(|s| s.server.is_none())),
        "modules whose types are in a compiler PDB are patched by re-placing"
    );
    let grown = servers::grow(loaded, &inputs, &mut states, &mut types, uses.as_mut())?;
    if [types[0].len(), types[1].len()] != before {
        appended = true;
        changed_spaces = [types_changed, true];
    }
    phase("pe-patch-type-servers");
    let mut retired = rustc_hash::FxHashSet::default();
    let mut retired_ranges = Vec::new();
    let mut retired_lines = Vec::new();
    // The re-placed modules' IPI records before the patch.
    let mut old_ids = Vec::new();
    if replacing && graphs.iter().any(Option::is_some) {
        // A re-placing patch need not match a full link's bytes: changed
        // graphs append what they no longer share with their old records,
        // and no existing index moves or changes. One table over the type
        // streams serves every changed graph: each reuses only records the
        // changed modules' previous graphs mapped to, and indexing whole
        // streams once per module made a patch of many modules quadratic.
        let embedded: Vec<usize> =
            (0..changes.len()).filter(|&i| graphs[i].is_some() && states[i].server.is_none()).collect();
        let mut tables = None;
        if !embedded.is_empty() {
            let seeds = |space: Space| -> Vec<usize> {
                (embedded.iter().flat_map(|&i| states[i].map.records.iter()))
                    .filter(|index| index.space == space && index.value != u32::MAX)
                    .map(|index| (index.value - FIRST) as usize)
                    .collect()
            };
            let (tpi_seeds, ipi_seeds) = (seeds(Space::Type), seeds(Space::Id));
            let [tpi, ipi] = std::mem::take(&mut types);
            tables = Some((
                bald_codeview_incremental::indexed::<false>(tpi, tpi_seeds)?,
                bald_codeview_incremental::indexed::<false>(ipi, ipi_seeds)?,
            ));
        }
        // Graphs with nothing to reuse merge at once (`bald_pdb_incremental_fresh`); otherwise
        // what each shares with the tables as they are is found in
        // parallel, and merging the rest stays in module order.
        let mut fresh: Vec<Option<bald_pdb_incremental_fresh::Merged>> = (0..changes.len()).map(|_| None).collect();
        let mut fresh_end = [0; 2];
        if let Some((tpi, ipi)) = tables.as_mut() {
            fresh_end = [tpi.records.len(), ipi.records.len()];
            let graphs: Vec<&[u8]> = embedded.iter().map(|&i| changes[i].input.types).collect();
            if let Some(merged) = bald_pdb_incremental_fresh::merge(par, &graphs, tpi, ipi)? {
                for (&i, merged) in embedded.iter().zip(merged) {
                    fresh[i] = Some(merged);
                }
            }
        }
        let mut prepared: Vec<Option<_>> = match &tables {
            Some(_) if fresh.iter().any(Option::is_some) => Vec::new(),
            Some((tpi, ipi)) => {
                use rayon::prelude::*;
                par.into_iter(0..changes.len())
                    .map(|i| {
                        if !embedded.contains(&i) {
                            return Ok(None);
                        }
                        let graph = bald_codeview_incremental::known::parse(changes[i].input.types)?;
                        bald_codeview_incremental::known::prepare(graph, tpi, ipi).map(Some)
                    })
                    .collect::<Result<_>>()?
            }
            None => Vec::new(),
        };
        for (i, change) in changes.iter().enumerate() {
            if graphs[i].is_none() {
                continue;
            }
            let state = &mut states[i];
            // Names as they are now: a re-placing patch's modules may name
            // new sources.
            state.names = std::borrow::Cow::Owned(names(&change.input));
            state.fresh = false;
            if state.server.is_some() {
                // Its map is its compiler PDB's, which `servers::grow` grew.
                let map = std::mem::take(&mut state.map);
                new_states.push((change.module, serialize_state(&type_digest(change.input.types), state)));
                state.map = map;
                continue;
            }
            let (tpi, ipi) = tables.as_mut().context("no type table for a changed graph")?;
            let (map, start, end) = match fresh[i].take() {
                Some((map, end)) => (map, std::mem::replace(&mut fresh_end, end), end),
                None => {
                    let start = [tpi.records.len(), ipi.records.len()];
                    let graph = prepared.get_mut(i).and_then(Option::take).context("no prepared type graph")?;
                    let map = graph.merge(tpi, ipi)?;
                    (map, start, [tpi.records.len(), ipi.records.len()])
                }
            };
            if let Some(uses) = uses.as_mut() {
                retired.extend(uses.move_types(&state.map, &map, end[0])?);
            }
            state.owned = supersede(state, &map, start);
            old_ids.extend(
                (state.map.records.iter())
                    .filter(|index| index.space == types::Space::Id && index.value != u32::MAX)
                    .map(|index| index.value),
            );
            state.map = map;
            state.total = end;
            (state.before, state.after) = (state.total, state.total);
            state.history = None;
            let digest = type_digest(change.input.types);
            new_states.push((change.module, serialize_state(&digest, state)));
        }
        if let Some((tpi, ipi)) = tables {
            types = [tpi.records, ipi.records];
        }
        // Superseded definitions become forward references, so lookups by
        // name find the appended ones.
        if let (Some(hashes), Some(uses)) = (old_hashes[0].as_mut(), &uses) {
            retired.retain(|&index| uses.type_count(index) == 0);
            retired_ranges = retire_definitions(&mut types[0], hashes, &retired)?;
        }
        if let Some(hashes) = old_hashes[1].as_mut() {
            let appended = before[1]..types[1].len();
            retired_lines = retire_source_lines(&mut types[1], hashes, &old_ids, appended)?;
        }
        phase("pe-patch-type-append");
        changed_spaces = [types_changed, true];
        appended = true;
    } else if graphs.iter().flatten().any(Result::is_err)
        || graphs.iter().zip(&states).any(|(g, s)| g.is_some() && s.history.is_some())
    {
        ensure!(graphs.iter().filter(|g| g.is_some()).count() == 1, "multiple type graphs changed");
        let i = graphs.iter().position(Option::is_some).unwrap();
        let bounded = if states[i].history.is_none() {
            rebuild_graph(changes[i].input.types, &mut states[i], &types).ok()
        } else {
            None
        };
        phase("pe-patch-type-prefix");
        if let Some(next) = bounded {
            types = next;
        } else {
            let (next, repair) =
                reindex::rebuild(changes[i].input.types, &mut states[i], &types, changes[i].module, phase)?;
            for (j, state) in states.iter_mut().enumerate() {
                if j != i {
                    repair.update_state(state)?;
                }
            }
            types = next;
            reindexed = Some(repair);
        }
        new_states.push((changes[i].module, serialize_state(changes[i].input.types, &states[i])));
        changed_spaces = [true; 2];
    } else {
        let mut replacements: BTreeMap<(usize, usize), Vec<u8>> = BTreeMap::new();
        for (state, graph) in states.iter().zip(graphs) {
            let Some(records) = graph else {
                continue;
            };
            let mut mapped = BTreeMap::new();
            for (i, StableRecord { index, old, new }) in records?.into_iter().enumerate() {
                let (space, ordinal) = position(&index);
                ensure!(types[space].get(ordinal) == Some(old.as_slice()), "type predecessor changed");
                if let Some(previous) = mapped.insert((space, ordinal), new.clone()) {
                    ensure!(previous == new, "type alias split");
                }
                if old != new {
                    ensure!(state.owned[i], "shared type changed");
                    replacements.insert((space, ordinal), new);
                }
            }
        }
        for (space, current) in types.iter_mut().enumerate() {
            if !replacements.keys().any(|(s, _)| *s == space) {
                continue;
            }
            *current = bald_pdb_incremental_edits::edits::replace_records(par, current, space, &replacements)?;
        }
        for (space, _) in replacements.keys() {
            changed_spaces[*space] = true;
        }
    }
    phase("pe-patch-type-maps");
    let mut dbi = stream(3)?;
    let mut name_stream = stream(6)?;
    // Modules the patch adds (objects it pulled in, and new import thunks'
    // DLLs) come after the DBI's last, each with a new module stream. A
    // change names its object; import thunks' modules are no objects'.
    let linker = bald_pdb_incremental_edits::edits::has_linker_module(&dbi)?;
    let old_linker = bald_pdb_incremental_edits::edits::module_count(&dbi)? - 1;
    let mut objects = bald_pdb_incremental_linker::object_modules(&dbi)?;
    let known = objects.len();
    let added: Vec<&Change<'_>> = changes.iter().filter(|c| c.module >= known).collect();
    let thunks = linker_modules::existing_thunks(par, &reader, &mut dbi, &edits, &mut streams)?;
    if replacing {
        let strings = changes.iter().flat_map(|c| {
            c.input.sources.iter().chain(c.input.symbol_names.iter().map(|(_, _, name)| name)).map(String::as_str)
        });
        if let Some(extended) = bald_pdb_incremental_edits::modules::extend_names(&name_stream, strings)? {
            name_stream = extended;
            streams.insert(6, name_stream.clone());
        }
    }
    let inserted = !added.is_empty() || !thunks.is_empty();
    if inserted {
        ensure!(added.iter().enumerate().all(|(k, c)| c.module == known + k), "new PDB modules out of order");
        let first = reader.stream_count();
        let mut records: Vec<((&str, &str), u16, u16)> = added
            .iter()
            .enumerate()
            .map(|(k, c)| {
                let name = c.input.name.as_str();
                Ok((
                    (c.input.dbi_name.as_ref()).map_or((name, name), |(m, o)| (m.as_str(), o.as_str())),
                    u16::try_from(first + k).map_err(|e| int_context(e, "too many PDB streams"))?,
                    u16::try_from(c.input.sources.len()).map_err(|e| int_context(e, "too many source files"))?,
                ))
            })
            .collect::<Result<_>>()?;
        records.extend(thunks.records(first + added.len())?);
        bald_pdb_incremental_edits::modules::add_modules(&mut dbi, &records)?;
        let mut sources: Vec<&[String]> = added.iter().map(|c| c.input.sources.as_slice()).collect();
        sources.resize(records.len(), &[]);
        bald_pdb_incremental_edits::modules::add_file_info(&mut dbi, &sources, linker)?;
        // A module stream of its signature and no global references.
        for k in 0..added.len() {
            streams.insert(first + k, vec![4, 0, 0, 0, 0, 0, 0, 0]);
        }
        thunks.write(&mut dbi, &mut streams, first + added.len(), &edits)?;
    }
    // Each change's object module, by its DBI index.
    if inserted {
        objects = bald_pdb_incremental_linker::object_modules(&dbi)?;
    }
    let index_of = |module: usize| objects.get(module).copied().context("no such PDB module");
    let names = bald_pdb_incremental_edits::edits::name_ids(&name_stream)?;
    if !replacing {
        let modules = changes.iter().map(|c| Ok((index_of(c.module)?, &c.input))).collect::<Result<Vec<_>>>()?;
        streams.extend(bald_pdb_incremental_frames::replace(&dbi, &modules, &names, stream)?);
    }
    // Each changed module's stream, in parallel: a commit that changed a
    // header rebuilds dozens.
    use bald_par::ParIteratorExt as _;
    use rayon::prelude::*;
    let mut updates = (par.iter(changes).zip(&states))
        .map_par(|par, (change, state)| {
            Ok((change, crate::build_module_stream(par, &change.input, &names, &state.map, &types[1])?))
        })
        .collect::<Result<Vec<_>>>()?;
    let module_end = 64usize.checked_add(u32_at(&dbi, 24)? as usize).context("DBI overflow")?;
    let contribution_end = module_end.checked_add(u32_at(&dbi, 28)? as usize).context("DBI overflow")?;
    let records_stream = u16_at(&dbi, 20)? as usize;
    let mut global = reader.stream_reserving(par, records_stream, spare)?.context("missing PDB stream")?;
    // The global records only grow, except where a procedure reference is
    // patched in place or a repair reindexes them: otherwise `write_back`
    // need not compare the old ones, hundreds of MiB, with the file.
    let old_global_len = global.len();
    let mut global_rewritten = reindexed.is_some();
    let globals_hash_stream = u16_at(&dbi, 12)? as usize;
    let mut globals_hash = None;
    // Whether a patch changed the hash, which is then written again.
    let mut hash_changed = false;
    // Whether the full link found every global and public name ASCII, and
    // no patch since added one that is not (`bald_pdb_uses`).
    let names_ascii = uses.as_ref().is_some_and(Uses::names_ascii);
    let mut psi_ascii = names_ascii;
    let read_hash = || -> Result<GlobalsHash> {
        let mut hash = GlobalsHash::parse(&stream(globals_hash_stream)?)?;
        hash.trust_ascii(names_ascii);
        Ok(hash)
    };
    if let Some(repair) = &reindexed {
        streams.extend(reindex::modules(par, &reader, &dbi, repair, &types[1], &mut global)?);
    }
    phase("pe-patch-module-symbols");
    let mut module_streams = Vec::with_capacity(updates.len());
    // Keep the old module streams for one shared pass over global procedure references.
    let prior = (par.iter(&updates))
        .map_par(|par, (change, _)| {
            let module = index_of(change.module)?;
            let at = bald_pdb_incremental_edits::edits::module_record(&dbi, module)?;
            ensure!(at + 64 <= module_end, "wrong DBI module");
            let module_stream = usize::from(u16_at(&dbi, at + 34)?);
            let old = match streams.get(&module_stream) {
                Some(data) => std::borrow::Cow::Borrowed(data.as_slice()),
                None => std::borrow::Cow::Owned(reader.stream(par, module_stream)?.context("missing PDB stream")?),
            };
            Ok((module, at, module_stream, Prior { stream: old, size: u32_at(&dbi, at + 36)? }))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut jobs = Vec::new();
    let mut job_of = Vec::with_capacity(updates.len());
    let patches: Vec<_> = (par.iter(&updates).zip(&prior))
        .map(|((_, built), (_, _, _, previous))| {
            let (old, new) = previous.symbols(built)?;
            crate::index::procedure_patches(old, old.len() as u32, new, new.len() as u32)
        })
        .collect();
    for (patches, (module, ..)) in patches.into_iter().zip(&prior) {
        job_of.push(match patches {
            Ok(patches) if !jobs.iter().any(|(m, _)| m == module) => {
                jobs.push((*module, patches));
                Ok(jobs.len() - 1)
            }
            Ok(_) => Err(anyhow::anyhow!("two changes of one PDB module")),
            Err(error) => Err(error),
        });
    }
    // Each reference is found by its name in the globals hash.
    let good = if jobs.is_empty() {
        Vec::new()
    } else {
        let hash = globals_hash.insert(read_hash()?);
        bald_pdb_globals::globals::patch_procedure_references(par, &mut global, &jobs, hash)
    };
    for (index, (change, built)) in updates.iter_mut().enumerate() {
        let (module, at, module_stream, ref previous) = prior[index];
        module_streams.push(module_stream);
        let old_lines_end =
            (previous.size as usize).checked_add(u32_at(&dbi, at + 44)? as usize).context("module size overflow")?;
        let patched = match &job_of[index] {
            // Each successful write verified the old offset first. When
            // none moved the old records still match, even for a module
            // with procedure references.
            Ok(job) if good[*job] => Ok(jobs[*job].1.iter().any(|(old, (new, ..))| old != new)),
            Ok(_) => Err(anyhow::anyhow!("missing or ambiguous procedure reference")),
            Err(error) => Err(anyhow::anyhow!("{error:#}")),
        };
        match patched {
            Ok(changed) => global_rewritten |= changed,
            Err(_) if change.contributions.is_some() => {
                if globals_hash.is_none() {
                    globals_hash = Some(read_hash()?);
                }
                hash_changed = true;
                phase("pe-patch-globals-parse");
                let (old, new) = previous.symbols(built)?;
                let hash = globals_hash.as_mut().unwrap();
                replace_procedures(par, old, old.len() as u32, new, new.len() as u32, module, &mut global, hash)?;
            }
            Err(error) => return Err(error),
        }
        if let Some(first) = change.contributions.as_ref().and_then(|c| c.first()) {
            dbi.get_mut(at + 4..at + 32).context("truncated DBI module")?.copy_from_slice(
                &bald_pdb_sections::sections::contribution(&bald_pdb_model::Contribution {
                    module: u16::try_from(module)?,
                    ..*first
                }),
            );
        }
        let old_module = &previous.stream;
        let carried = crate::index::carry_global_references(old_module, old_lines_end, &built.globals, &global);
        let references = match carried {
            Ok(references) => references,
            Err(_) if change.contributions.is_some() => {
                phase("pe-patch-procedures");
                if globals_hash.is_none() {
                    globals_hash = Some(read_hash()?);
                }
                hash_changed = true;
                let previous: Vec<u32> = old_module
                    .get(old_lines_end + 4..)
                    .unwrap_or_default()
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|b| u32::from_le_bytes(*b))
                    .collect();
                bald_pdb_globals::globals::replace_global_references(
                    par,
                    &built.globals,
                    &previous,
                    &mut global,
                    globals_hash.as_mut().unwrap(),
                    uses.as_mut(),
                )?
            }
            Err(error) => return Err(error),
        };
        built.bytes.truncate(built.bytes.len() - 4);
        built.bytes.extend_from_slice(&references);
        Le::put_at::<u32>(&mut dbi, at + 36, built.symbols_size);
        Le::put_at::<u32>(&mut dbi, at + 44, built.c13_size);
        for &bald_pdb_model::Resize { at: bald_pdb_model::ContributionAt { section, offset }, old, new } in
            &change.sizes
        {
            if old == new {
                continue;
            }
            // An empty section of the module may share the offset.
            let mut found = 0;
            for p in (module_end + 4..contribution_end).step_by(28) {
                if u16_at(&dbi, p)? == section
                    && u32_at(&dbi, p + 4)? == offset
                    && u16_at(&dbi, p + 16)? as usize == module
                    && u32_at(&dbi, p + 8)? == old
                {
                    Le::put_at::<u32>(&mut dbi, p + 8, new);
                    found += 1;
                }
            }
            ensure!(found == 1, "ambiguous or changed contribution");
            if u16_at(&dbi, at + 4)? == section && u32_at(&dbi, at + 8)? == offset && u32_at(&dbi, at + 12)? == old {
                Le::put_at::<u32>(&mut dbi, at + 12, new);
            }
        }
        for &bald_pdb_model::UpdateCrc { at: bald_pdb_model::ContributionAt { section, offset }, size, crc } in
            &change.data_crcs
        {
            let same = |dbi: &[u8], p: usize| -> Result<bool> {
                Ok(u16_at(dbi, p)? == section && u32_at(dbi, p + 4)? == offset && u32_at(dbi, p + 8)? == size)
            };
            let mut found = 0;
            for p in (module_end + 4..contribution_end).step_by(28) {
                if same(&dbi, p)? && u16_at(&dbi, p + 16)? as usize == module {
                    Le::put_at::<u32>(&mut dbi, p + 20, crc);
                    found += 1;
                }
            }
            ensure!(found == 1, "ambiguous or changed contribution");
            if same(&dbi, at + 4)? {
                Le::put_at::<u32>(&mut dbi, at + 24, crc);
            }
        }
    }
    if replacing {
        // A re-placed module's sources may change (a header it now
        // includes): so do its DBI file-info entries, as a full link's.
        let changed = (changes.iter())
            .filter(|c| c.contributions.is_some())
            .map(|c| Ok((index_of(c.module)?, c.input.sources.as_slice())))
            .collect::<Result<Vec<_>>>()?;
        bald_pdb_incremental_edits::modules::replace_file_info(&mut dbi, &changed)?;
    }
    bald_pdb_incremental_jumps::update(par, &reader, &mut dbi, &mut streams, (linker, &jumps), &mut edits)?;
    if changes.iter().any(|c| c.contributions.is_some()) || inserted || !edits.is_empty() || !moved.is_empty() {
        let mut replaced: Vec<(usize, Vec<bald_pdb_model::Contribution>)> = Vec::new();
        for c in changes {
            if let Some(list) = &c.contributions {
                let module = u16::try_from(index_of(c.module)?)?;
                let list = list.iter().map(|&c| bald_pdb_model::Contribution { module, ..c });
                replaced.push((usize::from(module), list.collect()));
            }
        }
        if linker && (inserted || edits.relists()) {
            let at = module_end + 4..contribution_end;
            replaced.push((old_linker, linker_modules::contributions(&dbi[at], old_linker, &edits, &dbi)?));
        }
        let replaced: Vec<(usize, &[bald_pdb_model::Contribution])> =
            replaced.iter().map(|(m, list)| (*m, list.as_slice())).collect();
        bald_pdb_incremental_edits::edits::replace_contributions(
            par,
            &mut dbi,
            module_end,
            contribution_end,
            &replaced,
            &moved.iter().map(|(section, list)| (*section, list.as_slice())).collect::<Vec<_>>(),
        )?;
    }
    phase("pe-patch-global-references");
    let gsi_ascii = globals_hash.as_ref().map_or(names_ascii, |hash| hash.names_ascii());
    if let Some(hash) = globals_hash.filter(|_| hash_changed) {
        streams.insert(globals_hash_stream, hash.encode()?);
        phase("pe-patch-globals-hash");
    }
    let mut publics: Vec<PublicSymbol<'_>> = changes.iter().flat_map(|c| c.publics.iter().cloned()).collect();
    // Each public's name is tested by each distinct test once: a patch's
    // changes usually share one, and testing it per change hashed every
    // name as many times.
    let mut retirers: Vec<bald_pdb_globals::globals::Retired<'_>> = Vec::new();
    for test in changes.iter().filter_map(|c| c.retired) {
        if !retirers.iter().any(|known| std::ptr::addr_eq(*known, test)) {
            retirers.push(test);
        }
    }
    let retiring = !retirers.is_empty();
    if !publics.is_empty() || aliases.is_some() || retiring {
        let retired = |name: &[u8]| retirers.iter().any(|f| f(name));
        let psi_stream = usize::from(u16_at(&dbi, 16)?);
        let psi = stream(psi_stream)?;
        if let Some(aliases) = aliases {
            aliases.append(&mut publics, &psi, &global)?;
        }
        let psi = bald_pdb_globals::globals::replace_publics(
            par,
            &psi,
            &mut global,
            &publics,
            retiring.then_some(&retired as bald_pdb_globals::globals::Retired<'_>),
            &mut psi_ascii,
        )?;
        streams.insert(psi_stream, psi);
        phase("pe-patch-publics");
    }
    streams.insert(records_stream, global);
    if let Some(headers) = sections
        && let Some(index) = bald_pdb_incremental_edits::sections::replace_section_map(&mut dbi, headers.headers)?
    {
        streams.insert(index, headers.headers.to_vec());
    }
    if linker {
        let sizes: Vec<_> = changes
            .iter()
            .flat_map(|c| c.sizes.iter().copied())
            .chain(edits.removed.iter().map(|c| bald_pdb_model::Resize {
                at: bald_pdb_model::ContributionAt { section: c.section, offset: c.offset },
                old: c.size,
                new: 0,
            }))
            .collect();
        linker_modules::refresh(par, &reader, &mut dbi, &mut streams, sections, &sizes, &edits.groups)?;
        phase("pe-patch-sections");
    }
    streams.insert(3, dbi);
    for ((_, built), module_stream) in updates.into_iter().zip(module_streams) {
        streams.insert(module_stream, built.bytes);
    }
    phase("pe-patch-global-records");
    // Appended type streams keep every old record where it was.
    let mut kept = bald_pdb_msf::msf::Kept::new();
    for (space, records) in types.into_iter().enumerate() {
        if !changed_spaces[space] {
            continue;
        }
        if appended {
            let end = records.offsets.get(before[space]).map_or(records.bytes.len(), |&o| o as usize);
            // Less, in TPI, the definitions retired in place.
            let mut ranges = Vec::new();
            let mut from = 56;
            for range in if space == 0 { &retired_ranges } else { &retired_lines } {
                ranges.push(from..range.start);
                from = range.end;
            }
            ranges.push(from..end);
            kept.insert(if space == 0 { 2 } else { 4 }, ranges);
        }
        let index = if space == 0 { 2 } else { 4 };
        let hash = hash_streams[space];
        // Bald places the two type hashes immediately before GSI/PSI/records.
        ensure!(usize::from(hash) + 4 - space == records_stream, "wrong type hash stream");
        // Appended records leave the others' hashes as they were.
        let (data, hashes) = if appended {
            let old = match old_hashes[space].take() {
                Some(old) => old,
                None => stream(usize::from(hash))?,
            };
            bald_codeview_type_stream::stream_after(par, records, hash, before[space], &old)?
        } else {
            bald_codeview_type_stream::stream(par, records, hash)?
        };
        streams.insert(index, data);
        streams.insert(usize::from(hash), hashes);
    }
    phase("pe-patch-type-hashes");
    if !global_rewritten {
        kept.insert(records_stream, std::iter::once(0..old_global_len).collect());
    }
    if let Some(grown) = grown {
        kept.insert(grown.stream, std::iter::once(0..grown.kept).collect());
        streams.insert(grown.stream, grown.bytes);
    }
    let mut info = info;
    info.get_mut(12..28).context("truncated GUID")?.copy_from_slice(&guid);
    streams.insert(1, info);
    let uses = uses.map(|mut uses| {
        uses.set_names_ascii(gsi_ascii && psi_ascii);
        uses.table_writes(guid)
    });
    // A re-placing patch matches a full link in behaviour, not bytes, so it
    // may grow streams in place rather than repack the whole file.
    let written = reader.write_back(par, streams, page_size, replacing, &kept)?;
    phase(match written.how {
        Rewrite::Pages => "pe-patch-pdb-pages",
        Rewrite::Grow => "pe-patch-pdb-grow",
        Rewrite::Repack => "pe-patch-pdb-repack",
    });
    Ok(Update {
        reindex: reindexed,
        states: new_states,
        repacked: written.how.repacked(),
        writes: written.writes,
        len: written.len,
        uses,
    })
}

struct Prior<'a> {
    stream: std::borrow::Cow<'a, [u8]>,
    size: u32,
}
impl Prior<'_> {
    /// Both the fast patch and the full replacement see only symbol prefixes.
    fn symbols<'a, 'b>(&'a self, new: &'b bald_pdb_model::ModuleStream) -> Result<(&'a [u8], &'b [u8])> {
        let old = self.stream.get(..self.size as usize).context("invalid PDB module symbol size")?;
        let new = new.bytes.get(..new.symbols_size as usize).context("invalid PDB module symbol size")?;
        Ok((old, new))
    }
}
