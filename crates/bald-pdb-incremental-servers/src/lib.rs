//! Re-placing modules whose types are in a compiler PDB (`/Zi`). Their map
//! is that PDB's, kept in the linked PDB (`bald_pdb_incremental_state::
//! servers`). Recompiling an object appends to its compiler PDB, and keeps
//! every record it had: a patch checks that it did, merges only the new
//! records, and appends their indices to the PDB's map.

use anyhow::{Context, Result, bail, ensure};
use bald_codeview_types::{self as types, Map};
use bald_pdb_incremental_state::{servers, state::State};
use bald_pdb_type_server::type_server::{Dependency, ServerStreams, named_stream};
use bald_pdb_uses::uses::Uses;
use rustc_hash::FxHashMap;

/// What a patch writes of the maps' stream: its index, its new bytes, and
/// how much of them it kept.
pub struct Written {
    pub stream: usize,
    pub bytes: Vec<u8>,
    pub kept: usize,
}

/// The maps' stream and the changed compiler PDBs, each checked to have
/// only grown.
pub struct Loaded {
    index: usize,
    stream: Vec<u8>,
    directory: servers::Directory,
    servers: Vec<(usize, ServerStreams)>,
    /// Whether one gained TPI records: the patch then appends to the TPI.
    pub types_grow: bool,
}

/// Whether `types` is a module's compiler-PDB reference (LF_TYPESERVER2).
pub fn names_server(types: &[u8]) -> bool {
    matches!(Dependency::parse(types), Ok(Some(_)))
}

/// Read the maps' stream and the changed compiler PDBs (`changed`, by
/// path), if a module of `inputs` (`states`) names one or one changed.
pub fn load(
    par: &bald_par::Par,
    (reader, info): (&bald_pdb_msf::msf::Reader<'_>, &[u8]),
    inputs: &[&[u8]],
    states: &[State<'_>],
    changed: &[(&str, &[u8])],
) -> Result<Option<Loaded>> {
    if changed.is_empty()
        && !inputs.iter().any(|input| names_server(input))
        && states.iter().all(|state| state.server.is_none())
    {
        return Ok(None);
    }
    let index = named_stream(info, servers::STREAM.as_bytes())?.context("the PDB has no compiler PDB maps")?;
    let stream = reader.stream(par, index)?.context("the PDB's compiler PDB maps are missing")?;
    let directory = servers::parse(&stream).context("the PDB's compiler PDB maps are unreadable")?;
    let mut loaded = Vec::new();
    let mut types_grow = false;
    for &(path, bytes) in changed {
        let at = (directory.entries.iter().position(|entry| entry.path == path))
            .with_context(|| format!("{path} changed, and no recorded module's types are in it"))?;
        let entry = &directory.entries[at];
        let (server, prefix) = ServerStreams::read_prefix(par, bytes, entry.counts)?;
        ensure!(server.guid == entry.guid && prefix == Some(entry.digest), "{path} was rewritten, not appended to");
        types_grow |= server.facts.counts[0] != entry.counts[0];
        loaded.push((at, server));
    }
    Ok(Some(Loaded { index, stream, directory, servers: loaded, types_grow }))
}

/// Check compiler PDBs that changed while none of the link's modules did:
/// one no module's types are in is another link's, while one that is must
/// only have grown, keeping its GUID and records, as [`load`] requires. A
/// rewritten or damaged one fails, so the link is full, as a fresh link
/// would warn of it (LNK4099) and drop those modules' types.
pub fn unchanged_modules(
    par: &bald_par::Par,
    (reader, info): (&bald_pdb_msf::msf::Reader<'_>, &[u8]),
    changed: &[(&str, &[u8])],
) -> Result<()> {
    let Some(index) = named_stream(info, servers::STREAM.as_bytes())? else {
        return Ok(());
    };
    let stream = reader.stream(par, index)?.context("the PDB's compiler PDB maps are missing")?;
    let directory = servers::parse(&stream).context("the PDB's compiler PDB maps are unreadable")?;
    for &(path, bytes) in changed {
        if let Some(entry) = directory.entries.iter().find(|entry| entry.path == path) {
            let (server, prefix) = ServerStreams::read_prefix(par, bytes, entry.counts)?;
            ensure!(server.guid == entry.guid && prefix == Some(entry.digest), "{path} was rewritten, not appended to");
        }
    }
    Ok(())
}

/// Give each compiler-PDB module of `inputs` (`states`) its map, grown by
/// what the changed compiler PDBs appended, which is merged into `types`
/// (whose TPI holds nothing unless `loaded.types_grow`). Returns the maps'
/// stream as it then is, if it changed.
pub fn grow(
    loaded: Option<Loaded>,
    inputs: &[&[u8]],
    states: &mut [State<'_>],
    types: &mut [types::Records; 2],
    mut uses: Option<&mut Uses<'_>>,
) -> Result<Option<Written>> {
    let Some(Loaded { index, stream, mut directory, servers: loaded, .. }) = loaded else {
        return Ok(None);
    };
    // A module the full link recorded no state for (an archive member's
    // first edit) names its compiler PDB only by its type-server record.
    let named: Vec<Option<Dependency<'_>>> =
        inputs.iter().map(|input| Dependency::parse(input)).collect::<Result<_>>()?;
    let kept = directory.at;
    let mut chunks = Vec::new();
    let mut maps: FxHashMap<usize, (Map, [u8; 16], u32)> = FxHashMap::default();
    for (at, server) in loaded {
        let entry = directory.entries[at].clone();
        let old = entry.map(&stream).context("unreadable compiler PDB map")?;
        let counts = server.facts.counts;
        let map = if counts == entry.counts {
            old
        } else {
            let (map, next) = bald_codeview_incremental::append_server(
                (server.types.iter(), server.ids.iter()),
                [entry.counts, counts],
                &old,
                std::mem::take(types),
            )?;
            *types = next;
            if let Some(uses) = uses.as_deref_mut()
                && counts[0] != entry.counts[0]
            {
                // Each module's map counted the old records; the new ones
                // are used now too.
                let added = map.records[entry.counts[0]..counts[0]].to_vec();
                uses.move_types(&Map::default(), &Map::embedded(added), types[0].len())?;
            }
            let chunk = servers::append(&mut directory, at, &map, counts, server.facts.digest)
                .context("cannot record the grown compiler PDB map")?;
            chunks.extend_from_slice(&chunk);
            map
        };
        maps.insert(at, (map, server.guid, server.age));
    }
    for (state, dependency) in states.iter_mut().zip(named) {
        if state.server.is_none()
            && let Some(dependency) = &dependency
        {
            ensure!(state.fresh, "a module's types moved to the compiler PDB {}", dependency.name);
            // By its GUID, if no other compiler PDB has it (Microsoft's CRT
            // PDBs share one).
            let mut found = directory.entries.iter().filter(|entry| entry.guid == dependency.guid);
            match (found.next(), found.next()) {
                (Some(entry), None) => state.server = Some(entry.path.clone()),
                _ => bail!("no single map of the compiler PDB {}", dependency.name),
            }
        }
        let Some(path) = &state.server else { continue };
        let at = (directory.entries.iter().position(|entry| &entry.path == path))
            .with_context(|| format!("no map of the compiler PDB {path}"))?;
        let entry = &directory.entries[at];
        let dependency = dependency.with_context(|| format!("a module no longer names {path}"))?;
        match maps.get(&at) {
            Some((map, guid, age)) => {
                dependency.validate(*guid, *age)?;
                state.map = map.clone();
            }
            None => {
                ensure!(dependency.guid == entry.guid, "a module names another compiler PDB than {path}");
                let map = entry.map(&stream).context("unreadable compiler PDB map")?;
                maps.insert(at, (map.clone(), entry.guid, u32::MAX));
                state.map = map;
            }
        }
    }
    if chunks.is_empty() {
        return Ok(None);
    }
    let mut bytes = stream;
    bytes.truncate(kept);
    bytes.extend_from_slice(&chunks);
    bytes.extend_from_slice(&servers::finish(&directory).context("cannot record the compiler PDB maps")?);
    Ok(Some(Written { stream: index, bytes, kept }))
}
