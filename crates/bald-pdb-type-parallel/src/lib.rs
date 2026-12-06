//! Parallel structural type grouping, followed by exact remapped-record checks.
//!
//! Fingerprints only propose equivalence classes. A mismatch falls back to the
//! scalar merger; malformed references remain errors. Cycles group as units, as
//! the scalar merger deduplicates them. Postorder ranks
//! preserve the scalar merger's first-encounter ordering, including forward edges.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{
    FIRST, Index, Map, Merged, Record, Records, Reference, Space, is_precompiled_end, parse_record, record_iter,
    search_components, u32_at,
};
use bald_error::implementation::integer_context as int_context;
use bald_graph_components::Components;
use bald_parallel_write::{SharedMut, UninitVec, assume_init_mut};
use bald_pdb_model::TypeSource;
use bald_pdb_type_server::type_server::{Dependency, Server};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHasher};
use std::mem::MaybeUninit;
use std::{
    hash::{Hash, Hasher},
    path::{Path, PathBuf},
};

struct Source<'a> {
    name: &'a str,
    input: Input<'a>,
}
enum Input<'a> {
    Embedded(&'a [u8]),
    Server(Server),
}
/// One source's records and references, as `fingerprint` reads them.
struct View<'v, 'a> {
    records: &'v [Record<'a>],
    references: &'v [Reference],
    id_start: Option<usize>,
}
/// A parsed source, borrowed from the merge's `Buffers`.
struct Parsed<'v, 'a> {
    records: &'v [Record<'a>],
    references: &'v [Reference],
    id_start: Option<usize>,
    /// Record indices in the scalar merger's order; a source has fewer than
    /// 2^32 records, as its references are numbered in `u32`.
    order: &'v [u32],
    hashes: &'v [u64],
}
#[derive(Clone, Copy)]
struct Entry {
    hash: u64,
    rank: u32,
}

fn dependency(value: u32, space: Space, id_start: Option<usize>) -> usize {
    (value - FIRST) as usize + if space == Space::Id { id_start.unwrap_or(0) } else { 0 }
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
            let target = dependency(value, reference.space, parsed.id_start);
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

/// Fingerprint every record, and list them in the scalar merger's order:
/// DFS postorder, continued as strongly connected components once a cycle
/// is found. A cycle's records take consecutive ranks in input order, and
/// each one's fingerprint covers the whole cycle and its position in it, so
/// an identical cycle groups as a unit, as the scalar merger's does.
fn fingerprint(parsed: &View<'_, '_>, order: &mut [u32], hashes: &mut [u64]) -> Result<()> {
    debug_assert!(order.len() == parsed.records.len() && hashes.len() == parsed.records.len());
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
                let target = dependency(value, reference.space, parsed.id_start);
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
            record_hash(parsed, hashes, index, &[], &mut bytes, &mut hash)?;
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
        let (records, references, id_start) = (&parsed.records, &parsed.references, parsed.id_start);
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
                    record_hash(parsed, hashes, member, members, &mut bytes, &mut whole)?;
                }
                let whole = whole.finish();
                for (position, &member) in members.iter().enumerate() {
                    let mut hash = FxHasher::default();
                    (u64::MAX, whole, position).hash(&mut hash);
                    hashes[member] = finish(hash.finish(), parsed.records[member].space);
                }
            } else {
                let mut hash = FxHasher::default();
                record_hash(parsed, hashes, members[0], &[], &mut bytes, &mut hash)?;
                hashes[members[0]] = finish(hash.finish(), parsed.records[members[0]].space);
            }
            for &member in members {
                emit(member);
                states[member] = 2;
            }
        }
    }
    ensure!(ordered == parsed.records.len(), "CodeView type postorder skipped records");
    Ok(())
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

fn id_start(source: &Source<'_>) -> Option<usize> {
    match &source.input {
        Input::Embedded(_) => None,
        Input::Server(server) => Some(server.types.len()),
    }
}

/// A source's record count, or `None` for precompiled types. Embedded
/// streams are only framed, not parsed, except to report a malformed record
/// before a precompiled-types end as an error, as parsing them would.
fn count(source: &Source<'_>) -> Result<Option<usize>> {
    match &source.input {
        Input::Embedded(bytes) => {
            ensure!(u32_at(bytes, 0)? == 4, "unsupported CodeView type signature");
            let mut records = 0usize;
            for bytes in record_iter(&bytes[4..]) {
                if is_precompiled_end(bytes?) {
                    each_record(source, &mut Vec::new(), |_| Ok(()))?;
                    return Ok(None);
                }
                records += 1;
            }
            Ok(Some(records))
        }
        Input::Server(server) => Ok(Some(server.types.len() + server.ids.len())),
    }
}

/// One source's exclusive ranges of the shared parse buffers.
struct Slots<'s, 'a> {
    records: &'s mut [MaybeUninit<Record<'a>>],
    order: &'s mut [u32],
    hashes: &'s mut [u64],
}

/// Parse a counted source into its slots, then fingerprint it, returning its
/// references. Every slot is written exactly once, or an error is returned.
fn parse<'a>(source: &'a Source<'a>, slots: Slots<'_, 'a>) -> Result<Vec<Reference>> {
    let Slots { records, order, hashes } = slots;
    let mut references = Vec::new();
    let mut next = 0usize;
    each_record(source, &mut references, |record| {
        let slot = records.get_mut(next).context("CodeView types changed while merging")?;
        slot.write(record);
        next += 1;
        Ok(())
    })?;
    ensure!(next == records.len(), "CodeView types changed while merging");
    // SAFETY: every record slot was initialized above, and `Slots` borrows
    // them exclusively.
    let view =
        View { records: unsafe { assume_init_mut(records) }, references: &references, id_start: id_start(source) };
    fingerprint(&view, order, hashes)?;
    Ok(references)
}

/// Split `buffer` into consecutive exclusive ranges of the given lengths.
fn split_ranges<T>(mut buffer: &mut [T], lengths: impl Iterator<Item = usize>) -> Vec<&mut [T]> {
    lengths
        .map(|length| {
            let (head, tail) = std::mem::take(&mut buffer).split_at_mut(length);
            buffer = tail;
            head
        })
        .collect()
}

/// Split `buffer` into consecutive shared ranges of the given lengths.
fn ranges<T>(mut buffer: &[T], lengths: impl Iterator<Item = usize>) -> Vec<&[T]> {
    lengths
        .map(|length| {
            let (head, tail) = buffer.split_at(length);
            buffer = tail;
            head
        })
        .collect()
}

fn outcome<T>(source: &Source<'_>, result: Result<Option<T>>) -> Result<Option<T>> {
    match result {
        // The scalar merger links without a type server it cannot read,
        // as link.exe does (LNK4099), and names the server in its warning.
        Err(_) if matches!(source.input, Input::Server(_)) => Ok(None),
        result => result.with_context(|| format!("{}: merging CodeView types", source.name)),
    }
}

/// Every source's parsed records, order and fingerprints, in exactly sized
/// buffers partitioned by source (`lengths`), and its own references. All
/// sources are live at once; whole allocations, released together after
/// merging, keep most of this peak out of the size-class magazines, which
/// would otherwise retain it for the rest of the link. Counting frames each
/// stream without parsing it, so references, which only parsing finds, stay
/// in one vector per source.
struct Buffers<'a> {
    lengths: Vec<usize>,
    records: Box<[Record<'a>]>,
    references: Vec<Vec<Reference>>,
    order: Vec<u32>,
    hashes: Vec<u64>,
}

impl<'a> Buffers<'a> {
    /// Parse and fingerprint every source, or `None` if one is unusable.
    fn parse(sources: &'a [Source<'a>]) -> Result<Option<Self>> {
        let counted: Vec<Result<Option<usize>>> =
            sources.par_iter().map(|source| outcome(source, count(source))).collect();
        let lengths: Vec<usize> =
            counted.iter().map(|counted| counted.as_ref().ok().copied().flatten().unwrap_or(0)).collect();
        let total = lengths.iter().try_fold(0usize, |total, &length| total.checked_add(length));
        let total = total.context("input type count overflow")?;
        let mut record_slots = Box::<[Record<'a>]>::new_uninit_slice(total);
        let mut order = vec![0u32; total];
        let mut hashes = vec![0u64; total];
        let jobs: Vec<_> = (sources.iter().zip(counted))
            .zip(split_ranges(&mut record_slots, lengths.iter().copied()))
            .zip(split_ranges(&mut order, lengths.iter().copied()))
            .zip(split_ranges(&mut hashes, lengths.iter().copied()))
            .map(|((((source, counted), records), order), hashes)| (source, counted, Slots { records, order, hashes }))
            .collect();
        // A source's outcome is its count's unless that succeeded. Errors take
        // precedence over unusable inputs, in source order.
        let outcomes: Vec<Result<Option<Vec<Reference>>>> = jobs
            .into_par_iter()
            .map(|(source, counted, slots)| match counted {
                Ok(Some(_)) => outcome(source, parse(source, slots).map(Some)),
                other => other.map(|_| None),
            })
            .collect();
        let outcomes: Vec<Option<Vec<Reference>>> = outcomes.into_iter().collect::<Result<_>>()?;
        let Some(references) = outcomes.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        // SAFETY: every source parsed successfully, initializing all of its
        // slots, and the sources' ranges partition the buffer.
        let records = unsafe { record_slots.assume_init() };
        Ok(Some(Self { lengths, records, references, order, hashes }))
    }

    fn parsed<'v>(&'v self, sources: &[Source<'_>]) -> Vec<Parsed<'v, 'a>> {
        let lengths = self.lengths.iter().copied();
        (sources.iter().zip(&self.references))
            .zip(ranges(&self.records, lengths.clone()))
            .zip(ranges(&self.order, lengths.clone()))
            .zip(ranges(&self.hashes, lengths))
            .map(|((((source, references), records), order), hashes)| Parsed {
                records,
                references,
                id_start: id_start(source),
                order,
                hashes,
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

fn grouped(parsed: &[Parsed<'_, '_>], force_collision: bool, phase: &mut dyn FnMut(&str)) -> Result<Option<Merged>> {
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
    let mut entries = UninitVec::new(total);
    let writer = entries.writer();
    parsed.par_iter().zip(&starts).for_each(|(source, &start)| {
        for (rank, &index) in source.order.iter().enumerate() {
            let index = index as usize;
            let entry = Entry {
                hash: if force_collision {
                    u64::from(source.records[index].space == Space::Id)
                } else {
                    source.hashes[index]
                },
                rank: (start + rank) as u32,
            };
            // SAFETY: prefix sums give each source a disjoint range, and its
            // postorder visits every record exactly once.
            unsafe { writer.write(start + rank, entry) };
        }
    });
    // SAFETY: the complete source ranges were initialized above.
    let entries = unsafe { entries.assume_init() };
    // Fingerprints only need their minimum input rank. Partition once into
    // independent hash tables instead of sorting every duplicate type record.
    // A shard is the fingerprint's top bits. hashbrown tags buckets with the
    // top seven bits of its hash and probes from the low ones, so give it the
    // fingerprint rotated to keep both clear of the shard bits.
    const SHARD_BITS: u32 = 7;
    const SHARDS: usize = 1 << SHARD_BITS;
    let table_hash = |hash: u64| hash.rotate_left(32);
    let batches: Vec<_> = entries
        .par_chunks(16384)
        .map(|batch| {
            let mut shards: [Vec<Entry>; SHARDS] = std::array::from_fn(|_| Vec::new());
            for &entry in batch {
                shards[(entry.hash >> (u64::BITS - SHARD_BITS)) as usize].push(entry);
            }
            shards
        })
        .collect();
    drop(entries);
    let mut representatives = vec![0u32; total];
    let writer = SharedMut::new(&mut representatives);
    (0..SHARDS).into_par_iter().for_each(|shard| {
        let mut table: hashbrown::HashTable<(u64, u32)> = hashbrown::HashTable::new();
        for batch in &batches {
            for entry in &batch[shard] {
                // Indexed batches and their shard buckets retain increasing
                // input rank. The first occurrence is already the minimum;
                // emit its representative now instead of looking it up again
                // in a second pass over every duplicate record.
                let representative = if let Some(previous) =
                    table.find(table_hash(entry.hash), |&(hash, _)| hash == entry.hash)
                {
                    previous.1
                } else {
                    table
                        .insert_unique(table_hash(entry.hash), (entry.hash, entry.rank), |&(hash, _)| table_hash(hash));
                    entry.rank
                };
                // SAFETY: each unique input rank belongs to exactly one shard.
                unsafe { writer.write(entry.rank as usize, representative) };
            }
        }
    });
    drop(batches);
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
        (representatives[start] as usize == start).then(|| &parsed[source].records[parsed[source].order[rank] as usize])
    };
    // Per chunk and namespace (types, then IDs): record count and bytes.
    let sizes: Vec<[(usize, usize); 2]> = chunks
        .par_iter()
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
        let indices = SharedMut::new(&mut indices);
        chunks.par_iter().zip(&positions).for_each(|((source, ranks), &position)| {
            let mut next = position.map(|(count, _)| count);
            for rank in ranks.clone() {
                if let Some(record) = canonical(*source, rank) {
                    let next = &mut next[usize::from(record.space == Space::Id)];
                    // SAFETY: every input rank belongs to exactly one chunk.
                    // The overflow check above bounds every value.
                    unsafe { indices.write(starts[*source] + rank, FIRST + *next as u32) };
                    *next += 1;
                }
            }
        });
    }
    let maps: Vec<Map> = parsed
        .par_iter()
        .zip(&starts)
        .map(|(source, &start)| {
            let mut records = vec![Index { space: Space::Type, value: 0 }; source.records.len()];
            for (rank, &index) in source.order.iter().enumerate() {
                let index = index as usize;
                records[index] = Index {
                    space: source.records[index].space,
                    value: indices[representatives[start + rank] as usize],
                };
            }
            Map { records: records.into(), id_start: source.id_start }
        })
        .collect();
    drop(indices);
    phase("pe-pdb-types-map");
    ensure!(next.iter().all(|&(_, bytes)| bytes <= u32::MAX as usize), "PDB type stream exceeds 4 GiB");
    let mut bytes = next.map(|(_, size)| vec![0u8; size]);
    let mut offsets = next.map(|(count, _)| vec![0u32; count]);
    {
        let [types, ids] = &mut bytes;
        let bytes = [SharedMut::new(types), SharedMut::new(ids)];
        let [types, ids] = &mut offsets;
        let offsets = [SharedMut::new(types), SharedMut::new(ids)];
        let written: Vec<Result<()>> = chunks
            .par_iter()
            .zip(&positions)
            .map(|((source, ranks), &position)| {
                let mut position = position;
                let mut scratch = Vec::new();
                for record in ranks.clone().filter_map(|rank| canonical(*source, rank)) {
                    remap_record(record, parsed[*source].references, &maps[*source], &mut scratch)?;
                    let space = usize::from(record.space == Space::Id);
                    let (count, at) = &mut position[space];
                    // SAFETY: prefix sums give every chunk disjoint record and
                    // byte ranges in each stream, sized from these records.
                    unsafe {
                        bytes[space].range(*at..*at + scratch.len()).copy_from_slice(&scratch);
                        offsets[space].write(*count, *at as u32);
                    }
                    *count += 1;
                    *at += scratch.len();
                }
                Ok(())
            })
            .collect();
        written.into_iter().collect::<Result<()>>()?;
    }
    drop(representatives);
    let [types, ids] = bytes;
    let [type_offsets, id_offsets] = offsets;
    let types = Records { bytes: types, offsets: type_offsets };
    let ids = Records { bytes: ids, offsets: id_offsets };
    phase("pe-pdb-types-remap");
    // Exact validation is essential: fingerprints are not evidence of equal
    // types. Compare every fully remapped input against its proposed canonical
    // payload. Parsing checked every reference before any grouping occurred.
    let checks: Vec<Result<bool>> = parsed
        .par_iter()
        .zip(&maps)
        .map(|(source, map)| {
            for (index, record) in source.records.iter().enumerate() {
                let mapped = map.records[index];
                let table = if mapped.space == Space::Type { &types } else { &ids };
                let Some(expected) = table.get((mapped.value - FIRST) as usize) else {
                    return Ok(false);
                };
                if !matches_remapped(record, source.references, map, expected)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
        .collect();
    for check in checks {
        if !check? {
            return Ok(None);
        }
    }
    phase("pe-pdb-types-check");
    Ok(Some(Merged { maps, types, ids, unusable: Vec::new() }))
}

pub fn merge_with_servers(
    modules: &[crate::TypeSource<'_>],
    output_dir: Option<&Path>,
    inputs: &[([u8; 16], PathBuf)],
    phase: &mut dyn FnMut(&str),
) -> Result<Option<Merged>> {
    let mut sources = Vec::new();
    let mut module_sources = Vec::with_capacity(modules.len());
    let mut servers: FxHashMap<PathBuf, usize> = FxHashMap::default();
    let mut unusable = Vec::new();
    for (module_index, module) in modules.iter().enumerate() {
        if module.types.is_empty() {
            module_sources.push(None);
            continue;
        }
        let source = if let Some(dependency) = Dependency::parse(module.types)? {
            let source = (|| -> Result<usize> {
                let path = dependency.resolve_with_inputs(module.name, output_dir, inputs)?;
                if let Some(&index) = servers.get(&path) {
                    let Source { input: Input::Server(server), .. } = &sources[index] else { unreachable!() };
                    dependency.validate(server.guid, server.age)?;
                    return Ok(index);
                }
                let server = Server::load(&path)?;
                dependency.validate(server.guid, server.age)?;
                sources.push(Source { name: module.name, input: Input::Server(server) });
                servers.insert(path, sources.len() - 1);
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
        } else {
            let index = sources.len();
            sources.push(Source { name: module.name, input: Input::Embedded(module.types) });
            index
        };
        module_sources.push(Some(source));
    }
    let Some(buffers) = Buffers::parse(&sources)? else {
        return Ok(None);
    };
    let parsed = buffers.parsed(&sources);
    phase("pe-pdb-types-parse");
    let Some(mut merged) = grouped(&parsed, false, phase)? else {
        return Ok(None);
    };
    merged.maps = module_sources
        .into_iter()
        .map(|source| source.map_or_else(Map::default, |index| merged.maps[index].clone()))
        .collect();
    merged.unusable = unusable;
    Ok(Some(merged))
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let buffers = Buffers::parse(&sources).unwrap().unwrap();
        let parsed = buffers.parsed(&sources);
        assert_eq!(parsed[0].hashes, parsed[1].hashes);
        let merged = grouped(&parsed, false, &mut |_| {}).unwrap().unwrap();
        assert_eq!(merged.types.len(), 1);
    }

    #[test]
    fn exact_check_rejects_a_deliberate_structural_hash_collision() {
        let mut bytes = vec![4, 0, 0, 0];
        bytes.extend_from_slice(&[10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0]);
        bytes.extend_from_slice(&[10, 0, 2, 16, 0x75, 0, 0, 0, 12, 0, 1, 0]);
        let sources = [Source { name: "collision.obj", input: Input::Embedded(&bytes) }];
        let buffers = Buffers::parse(&sources).unwrap().unwrap();
        assert!(grouped(&buffers.parsed(&sources), true, &mut |_| {}).unwrap().is_none());
    }
}
