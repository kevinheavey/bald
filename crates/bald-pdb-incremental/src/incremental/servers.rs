//! Re-placing modules whose types are in a compiler PDB (`/Zi`). Their map
//! is that PDB's, kept in the linked PDB (`bald_pdb_incremental_state::
//! servers`). Recompiling an object appends to its compiler PDB, and keeps
//! every record it had: a patch checks that it did, merges only the new
//! records, and appends their indices to the PDB's map.

use crate::types::{self, Map};
use anyhow::{Context, Result, bail, ensure};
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

/// Give each compiler-PDB module of `inputs` (`states`) its map, grown by
/// what the changed compiler PDBs (`changed`, by path) appended, which is
/// merged into `types`. Returns the maps' stream as it then is, if it
/// changed.
pub fn grow(
    (reader, info): (&crate::msf::Reader<'_>, &[u8]),
    inputs: &[&[u8]],
    states: &mut [State<'_>],
    changed: &[(&str, &[u8])],
    types: &mut [types::Records; 2],
    mut uses: Option<&mut Uses<'_>>,
) -> Result<Option<Written>> {
    // A module the full link recorded no state for (an archive member's
    // first edit) names its compiler PDB only by its type-server record.
    let named: Vec<Option<Dependency<'_>>> =
        inputs.iter().map(|input| Dependency::parse(input)).collect::<Result<_>>()?;
    if changed.is_empty() && named.iter().all(Option::is_none) && states.iter().all(|state| state.server.is_none()) {
        return Ok(None);
    }
    let index = named_stream(info, servers::STREAM.as_bytes())?.context("the PDB has no compiler PDB maps")?;
    let stream = reader.stream(index)?.context("the PDB's compiler PDB maps are missing")?;
    let mut directory = servers::parse(&stream).context("the PDB's compiler PDB maps are unreadable")?;
    let kept = directory.at;
    let mut chunks = Vec::new();
    let mut maps: FxHashMap<usize, (Map, [u8; 16], u32)> = FxHashMap::default();
    for &(path, bytes) in changed {
        let at = (directory.entries.iter().position(|entry| entry.path == path))
            .with_context(|| format!("{path} changed, and no recorded module's types are in it"))?;
        let entry = directory.entries[at].clone();
        let (server, prefix) = ServerStreams::read_prefix(bytes, entry.counts)?;
        ensure!(server.guid == entry.guid && prefix == Some(entry.digest), "{path} was rewritten, not appended to");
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
            if let Some(uses) = uses.as_deref_mut() {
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
