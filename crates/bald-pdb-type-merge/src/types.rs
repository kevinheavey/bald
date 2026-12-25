//! Embedded CodeView type merging. Object-file indices share one namespace;
//! PDB types (TPI) and item IDs (IPI) have independent index spaces.
//!
//! Wire layouts: Microsoft cvinfo.h and LLVM's CodeViewTypes/TpiStream docs.
//! Unknown records are rejected rather than copying potentially stale indices.

use bald_pdb_type_facts::ahead::Ready;
use bald_pdb_type_parallel as parallel;
mod precomp;

use crate::type_server::{Dependency, Resolutions, Server};
use anyhow::{Context, Result, ensure};
#[cfg(test)]
use bald_pdb_model::Module;
use bald_shared_prefix::Prefixed;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use bald_codeview_types::{
    FIRST, Index, Map, Merged, Record, ServerFacts, Space, Table, TypeSink, cstring_end, is_precompiled_end,
    merge_records, merge_records_after, parse_record, record_iter, u32_at,
};

#[cfg(test)]
pub(crate) fn merge(modules: &[Module<'_>], output_dir: Option<&Path>) -> Result<Merged> {
    bald_test_support_par::par(|par| merge_timed(par, modules, output_dir, &mut |_| {}))
}

#[cfg(test)]
fn merge_timed(
    par: &bald_par::Par,
    modules: &[Module<'_>],
    output_dir: Option<&Path>,
    phase: &mut dyn FnMut(&str),
) -> Result<Merged> {
    let sources: Vec<_> =
        modules.iter().map(|module| bald_pdb_model::TypeSource { name: &module.name, types: module.types }).collect();
    merge_sources_timed(par, &sources, output_dir, phase)
}

#[cfg(test)]
fn merge_sources_timed(
    par: &bald_par::Par,
    modules: &[bald_pdb_model::TypeSource<'_>],
    output_dir: Option<&Path>,
    phase: &mut dyn FnMut(&str),
) -> Result<Merged> {
    merge_sources_with_servers_timed(par, modules, output_dir, &[], phase)
}
pub fn merge_sources_with_servers_timed(
    par: &bald_par::Par,
    modules: &[bald_pdb_model::TypeSource<'_>],
    output_dir: Option<&Path>,
    inputs: &[([u8; 16], PathBuf)],
    phase: &mut dyn FnMut(&str),
) -> Result<Merged> {
    merge_sources_with_ifc_timed(par, modules, output_dir, inputs, None, &Ready::default(), None, phase)
}

/// `sink` may take the types, but does not where only one thread merges them.
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the merge's inputs")]
pub fn merge_sources_with_ifc_timed(
    par: &bald_par::Par,
    modules: &[bald_pdb_model::TypeSource<'_>],
    output_dir: Option<&Path>,
    inputs: &[([u8; 16], PathBuf)],
    ifcs: Option<&bald_pdb_type_server::ifc::Inputs>,
    ready: &Ready,
    sink: Option<&dyn TypeSink>,
    phase: &mut dyn FnMut(&str),
) -> Result<Merged> {
    if let Some(ifcs) = ifcs {
        return merge_sequential::<true>(par, modules, output_dir, inputs, Some(ifcs));
    }
    // A /Zi object embeds only its type-server reference: the types it adds
    // are in the server PDB, so embedded bytes do not measure the work.
    let large = || {
        modules.iter().map(|module| module.types.len()).fold(0usize, usize::saturating_add) >= 32 * 1024 * 1024
            || modules.iter().any(|module| matches!(Dependency::parse(module.types), Ok(Some(_))))
    };
    if !modules.iter().any(|m| precomp::uses(m.types))
        && (cfg!(test) || (rayon::current_num_threads() > 1 && large()))
        && let Some(merged) = parallel::merge_with_servers(par, modules, output_dir, inputs, ready, sink, phase)?
    {
        #[cfg(test)]
        {
            let scalar = merge_sequential::<false>(par, modules, output_dir, inputs, None)?;
            assert_eq!(merged.types.bytes, scalar.types.bytes);
            assert_eq!(merged.ids.bytes, scalar.ids.bytes);
            for (parallel, scalar) in merged.maps.iter().zip(&scalar.maps) {
                assert_eq!(parallel.records, scalar.records);
                assert_eq!(parallel.id_start, scalar.id_start);
            }
            assert_eq!(merged.unusable, scalar.unusable);
        }
        return Ok(merged);
    }
    merge_sequential::<false>(par, modules, output_dir, inputs, None)
}

/// A compiler PDB that was read. Its records are merged for the first module
/// it matches, and not kept for the modules it does not.
struct Identified {
    guid: [u8; 16],
    age: u32,
    merged: Option<Result<(Map, Arc<ServerFacts>), String>>,
}

fn merge_server(server: &Server, path: &Path, tpi: &mut Table, ipi: &mut Table) -> Result<(Map, Arc<ServerFacts>)> {
    let mut references = Vec::new();
    let records = server.parse_records(&mut references)?;
    let start = server.types.len();
    let values = merge_records(&records, &references, Some(start), tpi, ipi)?;
    let map = Map { records: values.into(), id_start: Some(start) };
    Ok((map, Arc::new(server.recorded_facts(path))))
}

fn merge_sequential<const IFC: bool>(
    par: &bald_par::Par,
    modules: &[bald_pdb_model::TypeSource<'_>],
    output_dir: Option<&Path>,
    inputs: &[([u8; 16], PathBuf)],
    ifcs: Option<&bald_pdb_type_server::ifc::Inputs>,
) -> Result<Merged> {
    let mut ifcs = ifcs.map(bald_pdb_type_server::ifc::Resolutions::new);
    let mut tpi = Table::default();
    let mut ipi = Table::default();
    let plan = precomp::Plan::new(modules)?;
    let mut maps = vec![Map::default(); modules.len()];
    // Microsoft CRT PDBs use a sentinel GUID, so identity alone is not a cache
    // key. Retain the resolved path and validate every dependency's GUID/age.
    let mut servers: FxHashMap<PathBuf, Result<Identified, String>> = FxHashMap::default();
    let mut facts = vec![None; modules.len()];
    let mut resolutions = Resolutions::default();
    let mut unusable = Vec::new();
    for index in plan.order(modules.len()) {
        let module = &modules[index];
        let result = (|| -> Result<Map> {
            if module.types.is_empty() {
                return Ok(Map::default());
            }
            ensure!(u32_at(module.types, 0)? == 4, "unsupported CodeView type signature");
            if let Some(dependency) = Dependency::parse(module.types)? {
                let map = (|| -> Result<Map> {
                    let path = resolutions.resolve(&dependency, module.name, output_dir, inputs)?;
                    let mut loaded = None;
                    let known = servers.entry(path.clone()).or_insert_with_key(|path| {
                        let server = Server::load(par, path).map_err(|error| format!("{error:#}"))?;
                        let identified = Identified { guid: server.guid, age: server.age, merged: None };
                        loaded = Some(server);
                        Ok(identified)
                    });
                    let known = known.as_mut().map_err(|error| anyhow::anyhow!("{error}"))?;
                    dependency.validate(known.guid, known.age)?;
                    if known.merged.is_none() {
                        // Read it again if the modules before all refused it.
                        let server = loaded.map_or_else(|| Server::load(par, &path), Ok)?;
                        let merged = merge_server(&server, &path, &mut tpi, &mut ipi);
                        known.merged = Some(merged.map_err(|error| format!("{error:#}")));
                    }
                    match known.merged.as_ref().expect("merged above") {
                        Ok((map, server)) => {
                            facts[index] = Some(server.clone());
                            Ok(map.clone())
                        }
                        Err(error) => anyhow::bail!("{error}"),
                    }
                })();
                // As lld-link and link.exe (LNK4099), link it without.
                return Ok(map.unwrap_or_else(|error| {
                    unusable.push((index, format!("{}: {error:#}", dependency.name)));
                    Map::default()
                }));
            }
            if let Some(why) = plan.unusable(index) {
                unusable.push((index, why.to_owned()));
                return Ok(Map::default());
            }
            let (raw, header) = plan.input(index, module.types, &maps)?;
            let mut references = Vec::new();
            let mut records = Vec::new();
            let mut ifc_indices = Vec::new();
            let mut has_end = false;
            for bytes in record_iter(raw) {
                let bytes = bytes?;
                if IFC && bald_pdb_type_server::ifc::is_placeholder(bytes) {
                    let index = ifcs.as_mut().expect("IFC inputs").resolve(bytes, &mut tpi, &mut ipi)?;
                    ifc_indices.push((records.len(), index));
                    records.push(Record { bytes: &[], refs_start: 0, refs_len: 0, space: index.space });
                } else if is_precompiled_end(bytes) {
                    ensure!(!has_end, "multiple LF_ENDPRECOMP records");
                    ensure!(bytes.len() == 8, "invalid LF_ENDPRECOMP record");
                    has_end = true;
                    records.push(Record { bytes, refs_start: 0, refs_len: 0, space: Space::Type });
                } else {
                    records.push(parse_record(bytes, &mut references)?);
                }
            }
            let Some((header, count)) = header else {
                let own = merge_records_after(&[], &records, &references, &mut tpi, &mut ipi, &ifc_indices)?;
                return Ok(Map::embedded(own));
            };
            let own = merge_records_after(&header[..count], &records, &references, &mut tpi, &mut ipi, &ifc_indices)?;
            // Each user of a header has its map's entries: share them.
            let records = Prefixed::new(header.clone(), count, own).expect("a prefix of the header's map");
            Ok(Map { records, id_start: None })
        })()
        .with_context(|| format!("{}: merging CodeView types", module.name))?;
        maps[index] = result;
    }
    unusable.sort_unstable();
    let servers = if facts.iter().any(Option::is_some) { facts } else { Vec::new() };
    Ok(Merged { maps, types: tpi.records, ids: ipi.records, unusable, servers })
}
