#![forbid(unsafe_code)]
//! Parallel type grouping by structural hash (`bald_pdb_type_facts`).
//!
//! Records with equal hashes are one type. Malformed references remain
//! errors. Cycles group as units, as the scalar merger deduplicates them.
//! Postorder ranks preserve the scalar merger's first-encounter ordering,
//! including forward edges.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Merged, Records, Reference, ServerFacts, Space, TypeSink, u32_at};
use bald_hash_groups::{Group, Groups};
use bald_par::{Par, ParIteratorExt};
use bald_parallel_write::prefetch_read;
use bald_pdb_model::TypeSource;
use bald_pdb_type_facts::ahead::Ready;
use bald_pdb_type_facts::{Facts, Numbering, Scratch, Streams, normalized};
use bald_pdb_type_giant as giant;
use bald_pdb_type_server::type_server::{Dependency, Resolutions, ServerStreams as Server};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

struct Source<'a> {
    name: &'a str,
    input: Input<'a>,
}
enum Input<'a> {
    Embedded(&'a [u8]),
    Server(Server),
}
/// A source's facts beside the bytes they describe.
#[derive(Clone, Copy)]
struct Parsed<'v> {
    facts: &'v Facts,
    streams: Streams<'v>,
    numbering: Numbering,
}
fn numbering(source: &Source<'_>) -> Numbering {
    match &source.input {
        Input::Embedded(_) => Numbering::Embedded,
        Input::Server(server) => Numbering::Server { types: server.types.len() },
    }
}

/// One source's facts, or `None` for precompiled types.
fn parse_source(
    par: &Par,
    source: &Source<'_>,
    ready: &Ready,
    scratch: &mut Scratch,
    split: bool,
) -> Result<Option<Facts>> {
    match &source.input {
        Input::Embedded(bytes) => {
            if let Some(facts) = ready.take(bytes) {
                return Ok(Some(facts));
            }
            if split
                && bytes.len() >= giant::MIN_BYTES
                && let Some((records, references)) = giant::parse(par, bytes)?
            {
                return bald_pdb_type_facts::parsed(bytes, &records, references).map(Some);
            }
            bald_pdb_type_facts::embedded(bytes, scratch)
        }
        Input::Server(server) => {
            bald_pdb_type_facts::server(streams(source), server.types.iter(), server.ids.iter(), scratch).map(Some)
        }
    }
}

/// Every source's facts, in source order.
struct Buffers {
    sources: Vec<Facts>,
}

fn outcome<T>(source: &Source<'_>, result: Result<Option<T>>) -> Result<Option<T>> {
    match result {
        // The scalar merger links without a type server it cannot read,
        // as link.exe does (LNK4099), and names the server in its warning.
        Err(_) if matches!(source.input, Input::Server(_)) => Ok(None),
        result => result.with_context(|| format!("{}: merging CodeView types", source.name)),
    }
}

impl Buffers {
    /// Parse and fingerprint every source, or `None` if one is unusable.
    /// Errors take precedence over unusable inputs, in source order.
    fn parse(par: &Par, sources: &[Source<'_>], ready: &Ready) -> Result<Option<Self>> {
        let workers = rayon::current_num_threads();
        let split = workers > 1
            && sources
                .iter()
                .filter(|source| matches!(source.input, Input::Embedded(bytes) if bytes.len() >= giant::MIN_BYTES))
                .nth(workers - 1)
                .is_none();
        // Collect in source order before choosing the first error.
        let outcomes: Vec<_> = par
            .iter(sources)
            .map_init_par(Scratch::default, |par, scratch, source| {
                outcome(source, parse_source(par, source, ready, scratch, split))
            })
            .collect();
        let outcomes: Vec<Option<Facts>> = outcomes.into_iter().collect::<Result<_>>()?;
        Ok(outcomes.into_iter().collect::<Option<Vec<_>>>().map(|sources| Self { sources }))
    }

    fn parsed<'v>(&'v self, sources: &'v [Source<'_>]) -> Vec<Parsed<'v>> {
        (sources.iter().zip(&self.sources))
            .map(|(source, facts)| Parsed { facts, streams: streams(source), numbering: numbering(source) })
            .collect()
    }
}

fn streams<'v>(source: &'v Source<'_>) -> Streams<'v> {
    match &source.input {
        Input::Embedded(bytes) => Streams::embedded(bytes),
        Input::Server(server) => Streams::server(server.types.bytes(), server.ids.bytes()),
    }
}

fn remap_record(source: &[u8], references: &[Reference], map: &Map, bytes: &mut Vec<u8>) -> Result<()> {
    normalized(source, bytes)?;
    for reference in references {
        let value = map.remap(u32_at(bytes, reference.at as usize)?, reference.space)?;
        Le::put_at::<u32>(bytes, reference.at as usize, value);
    }
    Ok(())
}

/// Records and their bytes, of the types and then of the IDs.
type Sizes = [(usize, usize); 2];

/// A type's first record: its rank in its source, and its group.
struct First {
    rank: u32,
    group: Group,
}
/// Set in a type's index if it is an item.
const ITEM: u32 = 1 << 31;

/// Records to a job; a compiler PDB can hold a twentieth of a link's.
const CHUNK: usize = 1 << 18;

fn grouped(
    par: &Par,
    parsed: &[Parsed<'_>],
    sink: Option<&dyn TypeSink>,
    phase: &mut dyn FnMut(&str),
) -> Result<Option<Merged>> {
    // The scalar path supports a larger total input count. Output type-index
    // limits apply independently in both paths.
    let Some(groups) = Groups::new(par, parsed.iter().map(|source| &source.facts.hashes).collect()) else {
        return Ok(None);
    };
    phase("pe-pdb-types-group");
    // The types' first records keep their input rank order, numbered separately
    // per namespace. A remapped record is its input padded to four bytes, so
    // size each chunk of ranks once; both numbering and the final streams then
    // proceed in parallel from the chunks' prefix sums.
    let chunks: Vec<(usize, std::ops::Range<usize>)> = parsed
        .iter()
        .enumerate()
        .flat_map(|(source, parsed)| {
            let len = parsed.facts.records.len();
            (0..len).step_by(CHUNK).map(move |at| (source, at..(at + CHUNK).min(len)))
        })
        .collect();
    // Per chunk and namespace (types, then IDs): record count and bytes.
    let (sizes, firsts): (Vec<Sizes>, Vec<Vec<First>>) = par
        .iter(&chunks)
        .map(|(source, ranks)| {
            let facts = parsed[*source].facts;
            let mut sizes = [(0, 0); 2];
            let mut firsts = Vec::new();
            for (rank, (group, first)) in ranks.clone().zip(groups.of(*source, ranks.start)) {
                if first {
                    let record = &facts.records[facts.index(rank)];
                    let size = &mut sizes[usize::from(record.space() == Space::Id)];
                    size.0 += 1;
                    size.1 += record.padded_len();
                    firsts.push(First { rank: rank as u32, group });
                }
            }
            (sizes, firsts)
        })
        .unzip();
    // Leave the TPI/IPI header in place, as `Records::default` does.
    let mut next = [(0usize, 56usize); 2];
    let positions: Vec<Sizes> = sizes
        .iter()
        .map(|sizes| {
            let position = next;
            for (next, size) in next.iter_mut().zip(sizes) {
                next.0 += size.0;
                next.1 += size.1;
            }
            position
        })
        .collect();
    ensure!(
        next.iter().all(|&(count, _)| {
            count == 0
                || u32::try_from(count - 1)
                    .ok()
                    .and_then(|count| FIRST.checked_add(count))
                    .is_some_and(|last| last < ITEM)
        }),
        "PDB type index overflow"
    );
    let indices = groups.values(par);
    par.into_iter((&chunks, &positions, &firsts)).for_each(|((source, _), position, firsts)| {
        let facts = parsed[*source].facts;
        let mut next = position.map(|(count, _)| FIRST + count as u32);
        for first in firsts {
            let item = facts.records[facts.index(first.rank as usize)].space() == Space::Id;
            let next = &mut next[usize::from(item)];
            indices.set(first.group, *next | if item { ITEM } else { 0 });
            *next += 1;
        }
    });
    let maps: Vec<Map> = (par.iter(parsed).enumerate())
        .map(|(at, source)| {
            let facts = source.facts;
            let mut records = vec![Index { space: Space::Type, value: 0 }; facts.records.len()];
            for (rank, index) in indices.of(groups.of(at, 0).map(|(group, _)| group)).enumerate() {
                let space = if index & ITEM != 0 { Space::Id } else { Space::Type };
                records[facts.index(rank)] = Index { space, value: index & !ITEM };
            }
            Map { records: records.into(), id_start: source.numbering.id_base() }
        })
        .collect();
    drop((indices, groups));
    phase("pe-pdb-types-map");
    ensure!(next.iter().all(|&(_, bytes)| bytes <= u32::MAX as usize), "PDB type stream exceeds 4 GiB");
    let sink = match sink {
        Some(sink) if sink.begin(next.map(|(_, size)| size), next[0].0)? => Some(sink),
        _ => None,
    };
    // Or only the header, which the sink's owner makes.
    let kept = if sink.is_some() { [(0, 56), next[1]] } else { next };
    let mut bytes = kept.map(|(_, size)| vec![0u8; size]);
    let mut offsets = next.map(|(count, _)| vec![0u32; count]);
    {
        // Partition both namespaces in rank order, leaving the headers intact.
        let mut data = bytes.each_mut().map(|stream| &mut stream[56..]);
        let mut rows = offsets.each_mut().map(Vec::as_mut_slice);
        let outputs: Vec<_> = sizes
            .iter()
            .zip(positions)
            .map(|(sizes, position)| {
                [0, 1].map(|i| {
                    let (count, len) = sizes[i];
                    let kept = if i == 0 && sink.is_some() { 0 } else { len };
                    (data[i].split_off_mut(..kept).unwrap(), rows[i].split_off_mut(..count).unwrap(), position[i])
                })
            })
            .collect();
        let written: Vec<Result<()>> = par
            .iter(&chunks)
            .zip(&firsts)
            .zip(outputs)
            .zip(&sizes)
            .map(|((((source, _), firsts), mut output), sizes)| {
                let mut scratch = Vec::new();
                let Parsed { facts, streams, .. } = parsed[*source];
                let mut taken = Vec::with_capacity(if sink.is_some() { sizes[0].1 } else { 0 });
                let mut written = [0; 2];
                for (position, first) in firsts.iter().enumerate() {
                    // The first records lie apart, in an input not read since
                    // it was hashed: fetch the next ones.
                    let next = |ahead| firsts.get(position + ahead);
                    let record_of = |first: &First| &facts.records[facts.index(first.rank as usize)];
                    next(16).into_iter().for_each(|first| prefetch_read(record_of(first)));
                    next(8).into_iter().for_each(|first| prefetch_read(streams.record(record_of(first))));
                    let record = record_of(first);
                    let references = record.references(&facts.references);
                    remap_record(streams.record(record), references, &maps[*source], &mut scratch)?;
                    let space = usize::from(record.space() == Space::Id);
                    let (bytes, offsets, (_, at)) = &mut output[space];
                    if space == 0 && sink.is_some() {
                        taken.extend_from_slice(&scratch);
                    } else {
                        bytes.split_off_mut(..scratch.len()).unwrap().copy_from_slice(&scratch);
                    }
                    let offset = &mut written[space];
                    offsets[*offset] = *at as u32;
                    *offset += 1;
                    *at += scratch.len();
                }
                debug_assert!(
                    output.iter().zip(written).all(|((bytes, rows, _), at)| bytes.is_empty() && rows.len() == at)
                );
                if let (Some(sink), [(_, offsets, (first, end)), _]) = (sink, &output)
                    && !taken.is_empty()
                {
                    sink.take(end - taken.len(), *first, offsets, taken)?;
                }
                Ok(())
            })
            .collect();
        written.into_iter().collect::<Result<()>>()?;
    }
    let [types, ids] = bytes;
    let [type_offsets, id_offsets] = offsets;
    let types = Records { bytes: types, offsets: type_offsets };
    let ids = Records { bytes: ids, offsets: id_offsets };
    phase("pe-pdb-types-remap");
    Ok(Some(Merged { maps, types, ids, unusable: Vec::new(), servers: Vec::new() }))
}

#[derive(Clone, Copy)]
struct ServerId(usize);
enum Loaded {
    Ready(Server),
    Used(usize),
    Failed(String),
}
enum ModulePlan<'a> {
    Empty,
    Embedded,
    Server { dependency: Dependency<'a>, id: Result<ServerId> },
}

pub fn merge_with_servers(
    par: &Par,
    modules: &[crate::TypeSource<'_>],
    output_dir: Option<&Path>,
    inputs: &[([u8; 16], PathBuf)],
    ready: &Ready,
    sink: Option<&dyn TypeSink>,
    phase: &mut dyn FnMut(&str),
) -> Result<Option<Merged>> {
    // Resolve every module's type server in module order, then read the
    // distinct servers at once: a /Zi link reads hundreds of compiler PDBs,
    // and reading them one by one dominated its type merge.
    let mut resolutions = Resolutions::default();
    let mut plans = Vec::with_capacity(modules.len());
    let mut paths = Vec::new();
    let mut seen = FxHashMap::default();
    for module in modules {
        plans.push(if module.types.is_empty() {
            ModulePlan::Empty
        } else if let Some(dependency) = Dependency::parse(module.types)? {
            let id = resolutions.resolve(&dependency, module.name, output_dir, inputs).map(|path| {
                *seen.entry(path).or_insert_with_key(|path| {
                    paths.push(path.clone());
                    ServerId(paths.len() - 1)
                })
            });
            ModulePlan::Server { dependency, id }
        } else {
            ModulePlan::Embedded
        });
    }
    // Errors are kept as messages: each module naming an unreadable server
    // reports it, as when each read it again.
    drop(seen);
    let mut loaded: Vec<_> = par
        .into_iter(paths)
        .map_par(|par, path| {
            let server =
                Server::load(par, &path).map_or_else(|error| Loaded::Failed(format!("{error:#}")), Loaded::Ready);
            (path, server)
        })
        .collect();
    let mut sources = Vec::new();
    let mut module_sources = Vec::with_capacity(modules.len());
    // Each source's compiler PDB, as patches recognize it again.
    let mut facts: FxHashMap<usize, Arc<ServerFacts>> = FxHashMap::default();
    let mut unusable = Vec::new();
    for (module_index, (module, plan)) in modules.iter().zip(plans).enumerate() {
        let source = match plan {
            ModulePlan::Empty => {
                module_sources.push(None);
                continue;
            }
            ModulePlan::Server { dependency, id } => {
                let source = (|| -> Result<usize> {
                    let (path, state) = &mut loaded[id?.0];
                    let server = match state {
                        Loaded::Used(index) => {
                            let Source { input: Input::Server(server), .. } = &sources[*index] else { unreachable!() };
                            dependency.validate(server.guid, server.age)?;
                            return Ok(*index);
                        }
                        Loaded::Ready(server) => server,
                        Loaded::Failed(error) => anyhow::bail!("{error}"),
                    };
                    // A server a module rejects stays available to later modules.
                    dependency.validate(server.guid, server.age)?;
                    facts.insert(sources.len(), Arc::new(server.recorded_facts(path)));
                    let Loaded::Ready(server) = std::mem::replace(state, Loaded::Used(sources.len())) else {
                        unreachable!()
                    };
                    sources.push(Source { name: module.name, input: Input::Server(server) });
                    Ok(sources.len() - 1)
                })();
                // As lld-link and link.exe (LNK4099), link it without.
                match source {
                    Ok(index) => index,
                    Err(error) => {
                        unusable.push((module_index, format!("{}: {error:#}", dependency.name)));
                        module_sources.push(None);
                        continue;
                    }
                }
            }
            ModulePlan::Embedded => {
                let index = sources.len();
                sources.push(Source { name: module.name, input: Input::Embedded(module.types) });
                index
            }
        };
        module_sources.push(Some(source));
    }
    drop(loaded);
    phase("pe-pdb-types-servers");
    let Some(buffers) = Buffers::parse(par, &sources, ready)? else {
        return Ok(None);
    };
    let parsed = buffers.parsed(&sources);
    phase("pe-pdb-types-parse");
    let Some(mut merged) = grouped(par, &parsed, sink, phase)? else {
        return Ok(None);
    };
    if !facts.is_empty() {
        merged.servers =
            module_sources.iter().map(|source| source.and_then(|index| facts.get(&index).cloned())).collect();
    }
    merged.maps = module_sources
        .into_iter()
        .map(|source| source.map_or_else(Map::default, |index| merged.maps[index].clone()))
        .collect();
    merged.unusable = unusable;
    // A large /Zi link's servers hold gigabytes: free them on every worker
    // rather than at the end of the merge on one thread.
    drop(parsed);
    drop(buffers);
    par.into_iter(sources).for_each(drop);
    phase("pe-pdb-types-free");
    Ok(Some(merged))
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_codeview_types::parse_record;

    #[test]
    fn a_missing_server_keeps_each_request_in_module_order() {
        let name = b"missing-pilot-type-server.pdb\0";
        let mut server = 4u32.to_le_bytes().to_vec();
        server.extend_from_slice(&((22 + name.len()) as u16).to_le_bytes());
        server.extend_from_slice(&0x1515u16.to_le_bytes());
        server.extend_from_slice(&[0; 20]);
        server.extend_from_slice(name);
        let modules = [
            TypeSource { name: "empty", types: &[] },
            TypeSource { name: "first", types: &server },
            TypeSource { name: "embedded", types: &[4, 0, 0, 0, 8, 0, 1, 16, 0x74, 0, 0, 0, 1, 0] },
            TypeSource { name: "second", types: &server },
        ];
        let merged = bald_test_support_par::par(|par| {
            merge_with_servers(par, &modules, None, &[], &Ready::default(), None, &mut |_| {})
        })
        .unwrap()
        .unwrap();
        assert_eq!(merged.unusable.iter().map(|(i, _)| *i).collect::<Vec<_>>(), [1, 3]);
        assert_eq!(merged.maps.iter().map(|m| m.records.len()).collect::<Vec<_>>(), [0, 0, 1, 0]);
    }

    #[test]
    fn structural_hash_normalizes_implicit_and_explicit_record_padding() {
        let raw = [8, 0, 1, 16, 0x74, 0, 0, 0, 1, 0];
        let record = parse_record(&raw, &mut Vec::new()).unwrap();
        let mut padded = Vec::new();
        normalized(record.bytes, &mut padded).unwrap();
        let inputs: Vec<_> =
            [&raw[..], &padded].into_iter().map(|bytes| [4u32.to_le_bytes().as_slice(), bytes].concat()).collect();
        let sources: Vec<_> =
            inputs.iter().map(|bytes| Source { name: "padding.obj", input: Input::Embedded(bytes) }).collect();
        let buffers =
            bald_test_support_par::par(|par| Buffers::parse(par, &sources, &Ready::default())).unwrap().unwrap();
        let parsed = buffers.parsed(&sources);
        assert!(parsed[0].facts.hashes == parsed[1].facts.hashes);
        let merged = bald_test_support_par::par(|par| grouped(par, &parsed, None, &mut |_| {})).unwrap().unwrap();
        assert_eq!(merged.types.len(), 1);
    }
}
