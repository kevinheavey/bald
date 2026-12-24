#![forbid(unsafe_code)]
//! Parallel structural type grouping, followed by exact remapped-record checks.
//!
//! Fingerprints only propose equivalence classes. A mismatch falls back to the
//! scalar merger; malformed references remain errors. Cycles group as units, as
//! the scalar merger deduplicates them. Postorder ranks
//! preserve the scalar merger's first-encounter ordering, including forward edges.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Merged, Records, Reference, ServerFacts, Space, u32_at};
use bald_error::implementation::integer_context as int_context;
use bald_par::{Par, ParIteratorExt};
use bald_pdb_model::TypeSource;
use bald_pdb_type_facts::ahead::Ready;
use bald_pdb_type_facts::{Facts, Numbering, Scratch, Streams, normalized};
use bald_pdb_type_giant as giant;
use bald_pdb_type_server::type_server::{Dependency, Resolutions, ServerStreams as Server};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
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
/// A record's fingerprint and input rank. Packed: one exists for every
/// input type record (tens of millions in a large link), and padding would
/// add a third to each.
#[derive(Clone, Copy)]
#[repr(C, packed(4))]
struct Entry {
    hash: u64,
    rank: u32,
}

/// Up to `BATCH` consecutive input ranks of one source, ordered by shard:
/// shard `s`'s entries are `entries[bounds[s]..bounds[s + 1]]`, in rank order.
struct Batch {
    entries: Box<[Entry]>,
    bounds: [u32; SHARDS + 1],
}

const BATCH: usize = 16 * 1024;
/// A fingerprint's shard is its top bits. hashbrown tags buckets with the
/// top seven bits of its hash and probes from the low ones, so the shard
/// tables take the fingerprint rotated to keep both clear of the shard bits.
const SHARD_BITS: u32 = 7;
const SHARDS: usize = 1 << SHARD_BITS;

fn shard(hash: u64) -> usize {
    (hash >> (u64::BITS - SHARD_BITS)) as usize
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

/// Compare the normalized/remapped record without first copying it into a
/// scratch buffer. Parsed references are ordered, disjoint four-byte fields.
fn matches_remapped(source: &[u8], references: &[Reference], map: &Map, expected: &[u8]) -> Result<bool> {
    let size = source.len().next_multiple_of(4);
    let length = u16::try_from(size - 2).map_err(|e| int_context(e, "PDB type record is too large"))?;
    if expected.len() != size || expected[..2] != length.to_le_bytes() {
        return Ok(false);
    }
    let mut at = 2;
    for reference in references {
        let offset = usize::from(reference.at);
        debug_assert!(offset >= at);
        if source[at..offset] != expected[at..offset]
            || map.remap(u32_at(source, offset)?, reference.space)? != u32_at(expected, offset)?
        {
            return Ok(false);
        }
        at = offset + 4;
    }
    if source[at..] != expected[at..source.len()] {
        return Ok(false);
    }
    Ok(expected[source.len()..].iter().enumerate().all(|(i, &byte)| byte == 0xf0 + (size - source.len() - i) as u8))
}

fn grouped<const FORCE_COLLISION: bool>(
    par: &Par,
    parsed: &[Parsed<'_>],
    phase: &mut dyn FnMut(&str),
) -> Result<Option<Merged>> {
    let mut starts = Vec::with_capacity(parsed.len());
    let mut total = 0usize;
    for source in parsed {
        starts.push(total);
        total = total.checked_add(source.facts.records.len()).context("input type count overflow")?;
    }
    // The scalar path supports a larger total input count without a flattened
    // rank array. Output type-index limits apply independently in both paths.
    if total > u32::MAX as usize {
        return Ok(None);
    }
    // Fingerprints only need their minimum input rank. Partition once into
    // independent hash tables instead of sorting every duplicate type record.
    // Each batch is one exactly sized array by shard, built straight from the
    // sources: a flat array of every entry, then per-shard vectors grown by
    // pushing, held about three times as many bytes at their peak.
    let ranges: Vec<(usize, std::ops::Range<usize>)> = parsed
        .iter()
        .enumerate()
        .flat_map(|(source, parsed)| {
            let len = parsed.facts.records.len();
            (0..len).step_by(BATCH).map(move |at| (source, at..(at + BATCH).min(len)))
        })
        .collect();
    let batches: Vec<Batch> = par
        .iter(&ranges)
        .map(|(source, ranks)| {
            let (start, source) = (starts[*source], &parsed[*source]);
            let hash = |rank: usize| {
                let index = source.facts.index(rank);
                if FORCE_COLLISION {
                    u64::from(source.facts.records[index].space() == Space::Id)
                } else {
                    source.facts.hashes[index]
                }
            };
            let mut bounds = [0u32; SHARDS + 1];
            for rank in ranks.clone() {
                bounds[shard(hash(rank)) + 1] += 1;
            }
            for shard in 0..SHARDS {
                bounds[shard + 1] += bounds[shard];
            }
            let mut next = bounds;
            let mut entries = vec![Entry { hash: 0, rank: 0 }; ranks.len()].into_boxed_slice();
            for rank in ranks.clone() {
                let hash = hash(rank);
                let at = &mut next[shard(hash)];
                entries[*at as usize] = Entry { hash, rank: (start + rank) as u32 };
                *at += 1;
            }
            Batch { entries, bounds }
        })
        .collect();
    drop(ranges);
    let table_hash = |hash: u64| hash.rotate_left(32);
    // Shards scatter to independent ranks. The join publishes all stores
    // before any representative is read.
    // Zero pages that the workers touch first: one thread took 40 ms to fill
    // Debug Clang's 40 million.
    let representatives = bytemuck::allocation::zeroed_vec::<AtomicU32>(total);
    par.into_iter(0..SHARDS).for_each(|shard| {
        let mut table: hashbrown::HashTable<(u64, u32)> = hashbrown::HashTable::new();
        for batch in &batches {
            for &Entry { hash, rank } in &batch.entries[batch.bounds[shard] as usize..batch.bounds[shard + 1] as usize]
            {
                // Batches and their shard ranges retain increasing input
                // rank. The first occurrence is already the minimum; emit
                // its representative now instead of looking it up again in a
                // second pass over every duplicate record.
                let representative = if let Some(previous) = table.find(table_hash(hash), |&(seen, _)| seen == hash) {
                    previous.1
                } else {
                    table.insert_unique(table_hash(hash), (hash, rank), |&(seen, _)| table_hash(seen));
                    rank
                };
                representatives[rank as usize].store(representative, Relaxed);
            }
        }
    });
    drop(batches);
    let representative = |rank: usize| representatives[rank].load(Relaxed) as usize;
    phase("pe-pdb-types-group");
    // Canonical records keep their input rank order, numbered separately per
    // namespace. A remapped record is its input padded to four bytes, so size
    // each chunk of ranks once; both numbering and the final streams then
    // proceed in parallel from the chunks' prefix sums.
    const CHUNK: usize = 16 * 1024;
    let chunks: Vec<(usize, std::ops::Range<usize>)> = parsed
        .iter()
        .enumerate()
        .flat_map(|(source, parsed)| {
            let len = parsed.facts.records.len();
            (0..len).step_by(CHUNK).map(move |at| (source, at..(at + CHUNK).min(len)))
        })
        .collect();
    let canonical = |source: usize, rank: usize| {
        let start = starts[source] + rank;
        let facts = parsed[source].facts;
        (representative(start) == start).then(|| &facts.records[facts.index(rank)])
    };
    // Per chunk and namespace (types, then IDs): record count and bytes.
    let sizes: Vec<[(usize, usize); 2]> = par
        .iter(&chunks)
        .map(|(source, ranks)| {
            let mut sizes = [(0, 0); 2];
            for record in ranks.clone().filter_map(|rank| canonical(*source, rank)) {
                let size = &mut sizes[usize::from(record.space() == Space::Id)];
                size.0 += 1;
                size.1 += record.padded_len();
            }
            sizes
        })
        .collect();
    // Leave the TPI/IPI header in place, as `Records::default` does.
    let mut next = [(0usize, 56usize); 2];
    let positions: Vec<[(usize, usize); 2]> = sizes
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
            count == 0 || u32::try_from(count - 1).ok().and_then(|count| FIRST.checked_add(count)).is_some()
        }),
        "PDB type index overflow"
    );
    // The namespace is already encoded in every fingerprint and retained in
    // each parsed record. This temporary rank table only needs the value.
    let mut indices = vec![0u32; total];
    {
        let mut tail = indices.as_mut_slice();
        let slots: Vec<_> = chunks.iter().map(|(_, ranks)| tail.split_off_mut(..ranks.len()).unwrap()).collect();
        // Chunks containing only duplicates need no indices or stream writes.
        par.into_iter((&chunks, &sizes, &positions, slots)).for_each(|((source, ranks), size, &position, slots)| {
            if size.iter().all(|&(count, _)| count == 0) {
                return;
            }
            let mut next = position.map(|(count, _)| count);
            for (rank, slot) in ranks.clone().zip(slots) {
                if let Some(record) = canonical(*source, rank) {
                    let next = &mut next[usize::from(record.space() == Space::Id)];
                    *slot = FIRST + *next as u32;
                    *next += 1;
                }
            }
        });
    }
    let maps: Vec<Map> = par
        .iter(parsed)
        .zip(&starts)
        .map(|(source, &start)| {
            let mut records = vec![Index { space: Space::Type, value: 0 }; source.facts.records.len()];
            for rank in 0..records.len() {
                let index = source.facts.index(rank);
                records[index] =
                    Index { space: source.facts.records[index].space(), value: indices[representative(start + rank)] };
            }
            Map { records: records.into(), id_start: source.numbering.id_base() }
        })
        .collect();
    drop(indices);
    phase("pe-pdb-types-map");
    ensure!(next.iter().all(|&(_, bytes)| bytes <= u32::MAX as usize), "PDB type stream exceeds 4 GiB");
    let mut bytes = next.map(|(_, size)| vec![0u8; size]);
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
                    (data[i].split_off_mut(..len).unwrap(), rows[i].split_off_mut(..count).unwrap(), position[i].1)
                })
            })
            .collect();
        let written: Vec<Result<()>> = par
            .iter(&chunks)
            .zip(outputs)
            .map(|((source, ranks), mut output)| {
                if output.iter().all(|(_, rows, _)| rows.is_empty()) {
                    return Ok(());
                }
                let mut scratch = Vec::new();
                for record in ranks.clone().filter_map(|rank| canonical(*source, rank)) {
                    let Parsed { facts, streams, .. } = parsed[*source];
                    let references = record.references(&facts.references);
                    remap_record(streams.record(record), references, &maps[*source], &mut scratch)?;
                    let (bytes, offsets, at) = &mut output[usize::from(record.space() == Space::Id)];
                    bytes.split_off_mut(..scratch.len()).unwrap().copy_from_slice(&scratch);
                    *offsets.split_off_first_mut().unwrap() = *at as u32;
                    *at += scratch.len();
                }
                debug_assert!(output.iter().all(|(bytes, rows, _)| bytes.is_empty() && rows.is_empty()));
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
    // Exact validation is essential: fingerprints are not evidence of equal
    // types. Compare every fully remapped duplicate against its proposed
    // canonical payload; a canonical record's payload is its own remapping.
    // Parsing checked every reference before any grouping occurred. Chunks
    // rather than sources balance the work: one compiler PDB can hold a
    // twentieth of a link's records.
    let checks: Vec<Result<bool>> = par
        .iter(&chunks)
        .map(|(source, ranks)| {
            let (parsed, map, start) = (&parsed[*source], &maps[*source], starts[*source]);
            for rank in ranks.clone() {
                if representative(start + rank) == start + rank {
                    continue;
                }
                let index = parsed.facts.index(rank);
                let mapped = map.records[index];
                let table = if mapped.space == Space::Type { &types } else { &ids };
                let Some(expected) = table.get((mapped.value - FIRST) as usize) else {
                    return Ok(false);
                };
                let record = &parsed.facts.records[index];
                let references = record.references(&parsed.facts.references);
                if !matches_remapped(parsed.streams.record(record), references, map, expected)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
        .collect();
    drop(representatives);
    for check in checks {
        if !check? {
            return Ok(None);
        }
    }
    phase("pe-pdb-types-check");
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
    let Some(mut merged) = grouped::<false>(par, &parsed, phase)? else {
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
            merge_with_servers(par, &modules, None, &[], &Ready::default(), &mut |_| {})
        })
        .unwrap()
        .unwrap();
        assert_eq!(merged.unusable.iter().map(|(i, _)| *i).collect::<Vec<_>>(), [1, 3]);
        assert_eq!(merged.maps.iter().map(|m| m.records.len()).collect::<Vec<_>>(), [0, 0, 1, 0]);
    }

    #[test]
    fn direct_comparison_checks_references_payload_lengths_and_padding() {
        let map = Map {
            records: vec![
                Index { space: Space::Type, value: FIRST + 7 },
                Index { space: Space::Id, value: FIRST + 11 },
            ]
            .into(),
            id_start: None,
        };
        for (kind, payload) in [
            (0x1001u16, [FIRST.to_le_bytes().as_slice(), &[1, 0]].concat()),
            (0x1601, [(FIRST + 1).to_le_bytes().as_slice(), &FIRST.to_le_bytes(), b"f\0"].concat()),
            (0x1605, [(FIRST + 1).to_le_bytes().as_slice(), b"name\0"].concat()),
        ] {
            let mut raw = ((payload.len() + 2) as u16).to_le_bytes().to_vec();
            raw.extend_from_slice(&kind.to_le_bytes());
            raw.extend_from_slice(&payload);
            let mut references = Vec::new();
            let record = parse_record(&raw, &mut references).unwrap();
            let mut expected = Vec::new();
            remap_record(record.bytes, &references, &map, &mut expected).unwrap();
            assert!(matches_remapped(record.bytes, &references, &map, &expected).unwrap());
            for i in 0..expected.len() {
                expected[i] ^= 1;
                assert!(!matches_remapped(record.bytes, &references, &map, &expected).unwrap());
                expected[i] ^= 1;
            }
            for size in 0..expected.len() {
                assert!(!matches_remapped(record.bytes, &references, &map, &expected[..size]).unwrap());
            }
        }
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
        assert_eq!(parsed[0].facts.hashes, parsed[1].facts.hashes);
        let merged = bald_test_support_par::par(|par| grouped::<false>(par, &parsed, &mut |_| {})).unwrap().unwrap();
        assert_eq!(merged.types.len(), 1);
    }

    #[test]
    fn exact_check_rejects_a_deliberate_structural_hash_collision() {
        let first = [4, 0, 0, 0, 10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0];
        let mut bytes = first.to_vec();
        bytes.extend_from_slice(&[10, 0, 2, 16, 0x75, 0, 0, 0, 12, 0, 1, 0]);
        // The second chunk has no output slots. Its last record must still be checked.
        let sources = [
            Source { name: "first.obj", input: Input::Embedded(&first) },
            Source { name: "collision.obj", input: Input::Embedded(&bytes) },
        ];
        let buffers =
            bald_test_support_par::par(|par| Buffers::parse(par, &sources, &Ready::default())).unwrap().unwrap();
        assert!(
            bald_test_support_par::par(|par| grouped::<true>(par, &buffers.parsed(&sources), &mut |_| {}))
                .unwrap()
                .is_none()
        );
    }
}
