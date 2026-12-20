#![forbid(unsafe_code)]
//! Parallel structural type grouping, followed by exact remapped-record checks.
//!
//! Fingerprints only propose equivalence classes. A mismatch falls back to the
//! scalar merger; malformed references remain errors. Cycles group as units, as
//! the scalar merger deduplicates them. Postorder ranks
//! preserve the scalar merger's first-encounter ordering, including forward edges.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{
    FIRST, Index, Map, Merged, Record, Records, Reference, ServerFacts, Space, is_precompiled_end, parse_record,
    record_iter, search_components, u32_at,
};
use bald_error::implementation::integer_context as int_context;
use bald_graph_components::Components;
use bald_par::{Par, ParIteratorExt};
use bald_pdb_model::TypeSource;
use bald_pdb_type_giant as giant;
use bald_pdb_type_server::type_server::{Dependency, Resolutions, ServerStreams as Server};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHasher};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::{
    hash::{Hash, Hasher},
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
#[derive(Clone, Copy)]
enum Numbering {
    Embedded,
    Server { types: usize },
}
impl Numbering {
    fn id_base(self) -> Option<usize> {
        match self {
            Self::Embedded => None,
            Self::Server { types } => Some(types),
        }
    }
    fn dependency(self, value: u32, space: Space) -> usize {
        (value - FIRST) as usize
            + match (space, self) {
                (Space::Id, Self::Server { types }) => types,
                _ => 0,
            }
    }
}
/// One source's records and references, as `fingerprint` reads them.
struct View<'v, 'a> {
    records: &'v [Record<'a>],
    references: &'v [Reference],
    numbering: Numbering,
}
/// A parsed source, borrowed from the merge's `Buffers`.
struct Parsed<'v, 'a> {
    records: &'v [Record<'a>],
    references: &'v [Reference],
    numbering: Numbering,
    /// Record indices in the scalar merger's order; a source has fewer than
    /// 2^32 records, as its references are numbered in `u32`.
    order: &'v [u32],
    hashes: &'v [u64],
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

fn normalized(record: &Record<'_>, bytes: &mut Vec<u8>) -> Result<()> {
    bytes.clear();
    bytes.extend_from_slice(record.bytes);
    let padding = (4 - bytes.len() % 4) % 4;
    for n in (1..=padding).rev() {
        bytes.push(0xf0 + n as u8);
    }
    let length = u16::try_from(bytes.len() - 2).map_err(|e| int_context(e, "PDB type record is too large"))?;
    Le::put_at::<u16>(bytes, 0, length);
    Ok(())
}

/// A record's structural hash: its normalized bytes, with each reference
/// replaced by its target's fingerprint or, for a target in `cycle` (the
/// input-ordered records of the cycle being hashed), its position there.
fn record_hash(
    parsed: &View<'_, '_>,
    hashes: &[u64],
    index: usize,
    cycle: &[usize],
    bytes: &mut Vec<u8>,
    hash: &mut FxHasher,
) -> Result<()> {
    let record = &parsed.records[index];
    let normalized = if record.bytes.len().is_multiple_of(4) {
        record.bytes
    } else {
        normalized(record, bytes)?;
        &bytes[..]
    };
    let mut at = 0;
    for reference in record.references(parsed.references) {
        let offset = usize::from(reference.at);
        // Length-delimited byte spans preserve field boundaries while
        // replacing local indices with structural target identities.
        normalized[at..offset].hash(hash);
        let value = u32_at(record.bytes, reference.at as usize)?;
        (reference.space == Space::Id).hash(hash);
        (value < FIRST).hash(hash);
        if value < FIRST {
            value.hash(hash);
        } else {
            let target = parsed.numbering.dependency(value, reference.space);
            match cycle.binary_search(&target) {
                Ok(position) => (u64::MAX, position).hash(hash),
                Err(_) => hashes[target].hash(hash),
            }
        }
        at = offset + 4;
    }
    normalized[at..].hash(hash);
    Ok(())
}

/// Reserve one bit for the output namespace. Even deliberately bad
/// fingerprints cannot merge types with item IDs.
fn finish(hash: u64, space: Space) -> u64 {
    (hash << 1) | u64::from(space == Space::Id)
}

/// `fingerprint` for a source whose every reference names an earlier record,
/// as compilers write type streams: its postorder is its input order, so one
/// pass hashes each record after its targets. False, with nothing to keep,
/// at the first reference that is not such a valid backward one; the search
/// then runs, and reports any error, as for every other source.
fn fingerprint_in_order(parsed: &View<'_, '_>, order: &mut [u32], hashes: &mut [u64]) -> Result<bool> {
    let mut bytes = Vec::new();
    for (index, record) in parsed.records.iter().enumerate() {
        // One pass validates each reference and feeds `record_hash`'s exact
        // sequence, so either path fingerprints equal records alike.
        let normalized = if record.bytes.len().is_multiple_of(4) {
            record.bytes
        } else {
            normalized(record, &mut bytes)?;
            &bytes[..]
        };
        let mut hash = FxHasher::default();
        let mut at = 0;
        for reference in record.references(parsed.references) {
            let offset = usize::from(reference.at);
            let Ok(value) = u32_at(record.bytes, offset) else {
                return Ok(false);
            };
            normalized[at..offset].hash(&mut hash);
            (reference.space == Space::Id).hash(&mut hash);
            (value < FIRST).hash(&mut hash);
            if value < FIRST {
                if reference.space != Space::Type && value != 0 {
                    return Ok(false);
                }
                value.hash(&mut hash);
            } else {
                let target = parsed.numbering.dependency(value, reference.space);
                if target >= index || parsed.records[target].space != reference.space {
                    return Ok(false);
                }
                hashes[target].hash(&mut hash);
            }
            at = offset + 4;
        }
        normalized[at..].hash(&mut hash);
        hashes[index] = finish(hash.finish(), record.space);
        order[index] = index as u32;
    }
    Ok(true)
}

/// Fingerprint every record, and list them in the scalar merger's order:
/// DFS postorder, continued as strongly connected components once a cycle
/// is found. A cycle's records take consecutive ranks in input order, and
/// each one's fingerprint covers the whole cycle and its position in it, so
/// an identical cycle groups as a unit, as the scalar merger's does.
fn fingerprint(parsed: &View<'_, '_>) -> Result<Fingerprints> {
    let mut order = vec![0u32; parsed.records.len()].into_boxed_slice();
    let mut hashes = vec![0u64; parsed.records.len()].into_boxed_slice();
    if fingerprint_in_order(parsed, &mut order, &mut hashes)? {
        return Ok(Fingerprints { order, hashes });
    }
    let mut states = vec![0u8; parsed.records.len()];
    // The postorder visits every record exactly once, filling `order`.
    let mut ordered = 0usize;
    let mut emit = |index: usize| {
        order[ordered] = index as u32;
        ordered += 1;
    };
    let mut stack = Vec::new();
    let mut bytes = Vec::new();
    // From the first cycle on: the component search, which records it may
    // treat as finished, and the components of one search, in order.
    let mut search: Option<(Components, Vec<bool>)> = None;
    let mut flat = Vec::new();
    let mut emitted: Vec<(usize, bool)> = Vec::new();
    for root in 0..parsed.records.len() {
        if states[root] == 2 {
            continue;
        }
        stack.push((root, 0usize));
        states[root] = 1;
        let mut cyclic = false;
        while let Some((index, next_ref)) = stack.last_mut() {
            let index = *index;
            let record = &parsed.records[index];
            let refs = record.references(parsed.references);
            if let Some(reference) = refs.get(*next_ref) {
                *next_ref += 1;
                let value = u32_at(record.bytes, reference.at as usize)?;
                if value < FIRST {
                    ensure!(reference.space == Space::Type || value == 0, "nonzero simple item ID {value:#x}");
                    continue;
                }
                let target = parsed.numbering.dependency(value, reference.space);
                let target_record = parsed.records.get(target).context("CodeView type index is out of range")?;
                ensure!(target_record.space == reference.space, "CodeView type/item index namespace mismatch");
                if states[target] == 1 {
                    cyclic = true;
                    break;
                }
                if states[target] == 0 {
                    states[target] = 1;
                    stack.push((target, 0));
                }
                continue;
            }
            let mut hash = FxHasher::default();
            record_hash(parsed, &hashes, index, &[], &mut bytes, &mut hash)?;
            hashes[index] = finish(hash.finish(), record.space);
            emit(index);
            states[index] = 2;
            if let Some((_, done)) = search.as_mut() {
                done[index] = true;
            }
            stack.pop();
        }
        if !cyclic {
            continue;
        }
        // As in the scalar merger: search components from this root only,
        // continuing its postorder, then return to the DFS.
        for (index, _) in stack.drain(..) {
            states[index] = 0;
        }
        let (state, done) = search.get_or_insert_with(|| {
            (Components::new(parsed.records.len()), states.iter().map(|&state| state == 2).collect())
        });
        // Hashes depend on earlier components' hashes, so record the order
        // first and hash afterwards, in the same order.
        flat.clear();
        emitted.clear();
        let (records, references, id_start) = (&parsed.records, &parsed.references, parsed.numbering.id_base());
        search_components(state, records, references, id_start, root, done, |members, cycle| {
            flat.extend_from_slice(members);
            emitted.push((flat.len(), cycle));
            Ok(())
        })?;
        let mut start = 0;
        for &(end, cycle) in &emitted {
            let members = &flat[start..end];
            start = end;
            if cycle {
                let mut whole = FxHasher::default();
                members.len().hash(&mut whole);
                for &member in members {
                    record_hash(parsed, &hashes, member, members, &mut bytes, &mut whole)?;
                }
                let whole = whole.finish();
                for (position, &member) in members.iter().enumerate() {
                    let mut hash = FxHasher::default();
                    (u64::MAX, whole, position).hash(&mut hash);
                    hashes[member] = finish(hash.finish(), parsed.records[member].space);
                }
            } else {
                let mut hash = FxHasher::default();
                record_hash(parsed, &hashes, members[0], &[], &mut bytes, &mut hash)?;
                hashes[members[0]] = finish(hash.finish(), parsed.records[members[0]].space);
            }
            for &member in members {
                emit(member);
                states[member] = 2;
            }
        }
    }
    ensure!(ordered == parsed.records.len(), "CodeView type postorder skipped records");
    Ok(Fingerprints { order, hashes })
}

/// Parse a source's records in type-index order, appending their references
/// to `references`. False for an embedded stream with precompiled types.
fn each_record<'a>(
    source: &'a Source<'a>,
    references: &mut Vec<Reference>,
    mut each: impl FnMut(Record<'a>) -> Result<()>,
) -> Result<bool> {
    let mut parse = |bytes: &'a [u8], expected: Option<Space>| -> Result<()> {
        let record = parse_record(bytes, references)?;
        if let Some(expected) = expected {
            ensure!(record.space == expected, "type-server record is in the wrong TPI/IPI namespace");
        }
        each(record)
    };
    match &source.input {
        Input::Embedded(bytes) => {
            ensure!(u32_at(bytes, 0)? == 4, "unsupported CodeView type signature");
            for bytes in record_iter(&bytes[4..]) {
                let bytes = bytes?;
                if is_precompiled_end(bytes) {
                    return Ok(false);
                }
                parse(bytes, None)?;
            }
        }
        Input::Server(server) => {
            let types = server.types.iter().map(|bytes| (bytes, Space::Type));
            for (bytes, space) in types.chain(server.ids.iter().map(|bytes| (bytes, Space::Id))) {
                parse(bytes, Some(space))?;
            }
        }
    }
    Ok(true)
}

fn numbering(source: &Source<'_>) -> Numbering {
    match &source.input {
        Input::Embedded(_) => Numbering::Embedded,
        Input::Server(server) => Numbering::Server { types: server.types.len() },
    }
}

/// One source's parsed records, references, order and fingerprints, each in
/// an exactly sized allocation. All sources are live at once until merging
/// ends; exact sizes leave no growth slack, and parsing grows only per-worker
/// scratch vectors reused across sources, so no grown-out copies are left in
/// the size-class magazines, which would retain them for the rest of the link.
struct SourceBuffers<'a> {
    records: Box<[Record<'a>]>,
    references: Box<[Reference]>,
    fingerprints: Fingerprints,
}
struct Fingerprints {
    order: Box<[u32]>,
    hashes: Box<[u64]>,
}

/// A worker's reused parse vectors.
#[derive(Default)]
struct Scratch<'a> {
    records: Vec<Record<'a>>,
    references: Vec<Reference>,
}

/// Parse and fingerprint one source, or `None` for precompiled types.
fn parse_source<'a>(
    par: &Par,
    source: &'a Source<'a>,
    scratch: &mut Scratch<'a>,
    split: bool,
) -> Result<Option<SourceBuffers<'a>>> {
    if split
        && let Input::Embedded(bytes) = source.input
        && bytes.len() >= giant::MIN_BYTES
        && let Some((records, references)) = giant::parse(par, bytes)?
    {
        return source_buffers(source, records, references).map(Some);
    }
    scratch.records.clear();
    scratch.references.clear();
    // A type server states its record count: parse straight into an exactly
    // sized table rather than copying out of the scratch one.
    let known = match &source.input {
        Input::Server(server) => Some(server.types.len() + server.ids.len()),
        Input::Embedded(_) => None,
    };
    let mut exact = Vec::with_capacity(known.unwrap_or(0));
    let records = if known.is_some() { &mut exact } else { &mut scratch.records };
    if !each_record(source, &mut scratch.references, |record| {
        records.push(record);
        Ok(())
    })? {
        return Ok(None);
    }
    // Exactly sized copies; the scratch vectors keep their capacity.
    let records: Box<[Record<'a>]> =
        if known.is_some() { exact.into_boxed_slice() } else { scratch.records.drain(..).collect() };
    let references: Box<[Reference]> = scratch.references.as_slice().into();
    source_buffers(source, records, references).map(Some)
}

fn source_buffers<'a>(
    source: &Source<'_>,
    records: Box<[Record<'a>]>,
    references: Box<[Reference]>,
) -> Result<SourceBuffers<'a>> {
    let view = View { records: &records, references: &references, numbering: numbering(source) };
    Ok(SourceBuffers { fingerprints: fingerprint(&view)?, records, references })
}

/// Every source's buffers, in source order.
struct Buffers<'a> {
    sources: Vec<SourceBuffers<'a>>,
}

fn outcome<T>(source: &Source<'_>, result: Result<Option<T>>) -> Result<Option<T>> {
    match result {
        // The scalar merger links without a type server it cannot read,
        // as link.exe does (LNK4099), and names the server in its warning.
        Err(_) if matches!(source.input, Input::Server(_)) => Ok(None),
        result => result.with_context(|| format!("{}: merging CodeView types", source.name)),
    }
}

impl<'a> Buffers<'a> {
    /// Parse and fingerprint every source, or `None` if one is unusable.
    /// Errors take precedence over unusable inputs, in source order.
    fn parse(par: &Par, sources: &'a [Source<'a>]) -> Result<Option<Self>> {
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
                outcome(source, parse_source(par, source, scratch, split))
            })
            .collect();
        let outcomes: Vec<Option<SourceBuffers<'a>>> = outcomes.into_iter().collect::<Result<_>>()?;
        let Some(sources) = outcomes.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        Ok(Some(Self { sources }))
    }
}

impl<'a> Buffers<'a> {
    fn parsed<'v>(&'v self, sources: &[Source<'_>]) -> Vec<Parsed<'v, 'a>> {
        (sources.iter().zip(&self.sources))
            .map(|(source, buffers)| Parsed {
                records: &buffers.records,
                references: &buffers.references,
                numbering: numbering(source),
                order: &buffers.fingerprints.order,
                hashes: &buffers.fingerprints.hashes,
            })
            .collect()
    }
}

fn remap_record(record: &Record<'_>, references: &[Reference], map: &Map, bytes: &mut Vec<u8>) -> Result<()> {
    normalized(record, bytes)?;
    for reference in record.references(references) {
        let value = map.remap(u32_at(bytes, reference.at as usize)?, reference.space)?;
        Le::put_at::<u32>(bytes, reference.at as usize, value);
    }
    Ok(())
}

/// Compare the normalized/remapped record without first copying it into a
/// scratch buffer. Parsed references are ordered, disjoint four-byte fields.
fn matches_remapped(record: &Record<'_>, references: &[Reference], map: &Map, expected: &[u8]) -> Result<bool> {
    let size = record.bytes.len().next_multiple_of(4);
    let length = u16::try_from(size - 2).map_err(|e| int_context(e, "PDB type record is too large"))?;
    if expected.len() != size || expected[..2] != length.to_le_bytes() {
        return Ok(false);
    }
    let mut at = 2;
    for reference in record.references(references) {
        let offset = usize::from(reference.at);
        debug_assert!(offset >= at);
        if record.bytes[at..offset] != expected[at..offset]
            || map.remap(u32_at(record.bytes, offset)?, reference.space)? != u32_at(expected, offset)?
        {
            return Ok(false);
        }
        at = offset + 4;
    }
    if record.bytes[at..] != expected[at..record.bytes.len()] {
        return Ok(false);
    }
    Ok(expected[record.bytes.len()..]
        .iter()
        .enumerate()
        .all(|(i, &byte)| byte == 0xf0 + (size - record.bytes.len() - i) as u8))
}

fn grouped<const FORCE_COLLISION: bool>(
    par: &Par,
    parsed: &[Parsed<'_, '_>],
    phase: &mut dyn FnMut(&str),
) -> Result<Option<Merged>> {
    let mut starts = Vec::with_capacity(parsed.len());
    let mut total = 0usize;
    for source in parsed {
        starts.push(total);
        total = total.checked_add(source.records.len()).context("input type count overflow")?;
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
            let len = parsed.order.len();
            (0..len).step_by(BATCH).map(move |at| (source, at..(at + BATCH).min(len)))
        })
        .collect();
    let batches: Vec<Batch> = par
        .iter(&ranges)
        .map(|(source, ranks)| {
            let (start, source) = (starts[*source], &parsed[*source]);
            let hash = |rank: usize| {
                let index = source.order[rank] as usize;
                if FORCE_COLLISION { u64::from(source.records[index].space == Space::Id) } else { source.hashes[index] }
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
    let representatives: Vec<_> = (0..total).map(|_| AtomicU32::new(0)).collect();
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
            let len = parsed.order.len();
            (0..len).step_by(CHUNK).map(move |at| (source, at..(at + CHUNK).min(len)))
        })
        .collect();
    let canonical = |source: usize, rank: usize| {
        let start = starts[source] + rank;
        (representative(start) == start).then(|| &parsed[source].records[parsed[source].order[rank] as usize])
    };
    // Per chunk and namespace (types, then IDs): record count and bytes.
    let sizes: Vec<[(usize, usize); 2]> = par
        .iter(&chunks)
        .map(|(source, ranks)| {
            let mut sizes = [(0, 0); 2];
            for record in ranks.clone().filter_map(|rank| canonical(*source, rank)) {
                let size = &mut sizes[usize::from(record.space == Space::Id)];
                size.0 += 1;
                size.1 += record.bytes.len().next_multiple_of(4);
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
                    let next = &mut next[usize::from(record.space == Space::Id)];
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
            let mut records = vec![Index { space: Space::Type, value: 0 }; source.records.len()];
            for (rank, &index) in source.order.iter().enumerate() {
                let index = index as usize;
                records[index] =
                    Index { space: source.records[index].space, value: indices[representative(start + rank)] };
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
                    remap_record(record, parsed[*source].references, &maps[*source], &mut scratch)?;
                    let (bytes, offsets, at) = &mut output[usize::from(record.space == Space::Id)];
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
                let index = parsed.order[rank] as usize;
                let mapped = map.records[index];
                let table = if mapped.space == Space::Type { &types } else { &ids };
                let Some(expected) = table.get((mapped.value - FIRST) as usize) else {
                    return Ok(false);
                };
                if !matches_remapped(&parsed.records[index], parsed.references, map, expected)? {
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
    let Some(buffers) = Buffers::parse(par, &sources)? else {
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
        let merged = bald_test_support_par::par(|par| merge_with_servers(par, &modules, None, &[], &mut |_| {}))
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
            remap_record(&record, &references, &map, &mut expected).unwrap();
            assert!(matches_remapped(&record, &references, &map, &expected).unwrap());
            for i in 0..expected.len() {
                expected[i] ^= 1;
                assert!(!matches_remapped(&record, &references, &map, &expected).unwrap());
                expected[i] ^= 1;
            }
            for size in 0..expected.len() {
                assert!(!matches_remapped(&record, &references, &map, &expected[..size]).unwrap());
            }
        }
    }

    #[test]
    fn structural_hash_normalizes_implicit_and_explicit_record_padding() {
        let raw = [8, 0, 1, 16, 0x74, 0, 0, 0, 1, 0];
        let record = parse_record(&raw, &mut Vec::new()).unwrap();
        let mut padded = Vec::new();
        normalized(&record, &mut padded).unwrap();
        let inputs: Vec<_> =
            [&raw[..], &padded].into_iter().map(|bytes| [4u32.to_le_bytes().as_slice(), bytes].concat()).collect();
        let sources: Vec<_> =
            inputs.iter().map(|bytes| Source { name: "padding.obj", input: Input::Embedded(bytes) }).collect();
        let buffers = bald_test_support_par::par(|par| Buffers::parse(par, &sources)).unwrap().unwrap();
        let parsed = buffers.parsed(&sources);
        assert_eq!(parsed[0].hashes, parsed[1].hashes);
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
        let buffers = bald_test_support_par::par(|par| Buffers::parse(par, &sources)).unwrap().unwrap();
        assert!(
            bald_test_support_par::par(|par| grouped::<true>(par, &buffers.parsed(&sources), &mut |_| {}))
                .unwrap()
                .is_none()
        );
    }
}
