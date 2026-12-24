#![forbid(unsafe_code)]
//! What merging needs of one source of CodeView types that depends on no
//! other: its records, their references, and each one's structural hash.
//!
//! This is half of a type merge's work. It borrows nothing, so it can be done
//! before the merge, while the link still reads its inputs (`ahead`).

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{
    FIRST, Record, Reference, Space, is_precompiled_end, parse_record, record_iter, search_components, u32_at,
};
use bald_error::implementation::integer_context as int_context;
use bald_graph_components::Components;
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};

pub mod ahead;

/// A record of a source's streams. A large link reads tens of millions.
#[derive(Clone, Copy)]
pub struct Rec {
    /// Where in its stream it starts.
    at: u32,
    /// Its first reference, and its space in the top bit.
    references: u32,
    reference_count: u16,
    /// Its length less two, as it states it.
    length: u16,
}
const ID: u32 = 1 << 31;

impl Rec {
    fn new(record: &Record<'_>, at: usize) -> Result<Self> {
        ensure!(record.refs_start < ID, "too many CodeView references");
        let space = if record.space == Space::Id { ID } else { 0 };
        Ok(Self {
            at: u32::try_from(at).map_err(|e| int_context(e, "CodeView type stream exceeds 4 GiB"))?,
            references: record.refs_start | space,
            reference_count: record.refs_len,
            length: (record.bytes.len() - 2) as u16,
        })
    }
    #[inline]
    pub fn space(&self) -> Space {
        if self.references & ID != 0 { Space::Id } else { Space::Type }
    }
    /// Its bytes, once padded as in a PDB.
    #[inline]
    pub fn padded_len(&self) -> usize {
        (usize::from(self.length) + 2).next_multiple_of(4)
    }
    #[inline]
    pub fn references<'r>(&self, references: &'r [Reference]) -> &'r [Reference] {
        let start = (self.references & !ID) as usize;
        &references[start..start + usize::from(self.reference_count)]
    }
}

/// The bytes that a source's records lie in: a type server keeps its items
/// apart from its types.
#[derive(Clone, Copy)]
pub struct Streams<'a> {
    types: &'a [u8],
    ids: &'a [u8],
}
impl<'a> Streams<'a> {
    pub fn embedded(bytes: &'a [u8]) -> Self {
        Self { types: bytes, ids: bytes }
    }
    pub fn server(types: &'a [u8], ids: &'a [u8]) -> Self {
        Self { types, ids }
    }
    #[inline]
    pub fn record(&self, record: &Rec) -> &'a [u8] {
        let stream = if record.space() == Space::Id { self.ids } else { self.types };
        &stream[record.at as usize..][..usize::from(record.length) + 2]
    }
}

#[derive(Clone, Copy)]
pub enum Numbering {
    Embedded,
    Server { types: usize },
}
impl Numbering {
    pub fn id_base(self) -> Option<usize> {
        match self {
            Self::Embedded => None,
            Self::Server { types } => Some(types),
        }
    }
    pub fn dependency(self, value: u32, space: Space) -> usize {
        (value - FIRST) as usize
            + match (space, self) {
                (Space::Id, Self::Server { types }) => types,
                _ => 0,
            }
    }
}
/// One source's records and references, as `fingerprint` reads them.
struct View<'v> {
    records: &'v [Rec],
    references: &'v [Reference],
    streams: Streams<'v>,
    numbering: Numbering,
}
impl<'v> View<'v> {
    /// The records as the component search takes them. Few sources need one.
    fn whole(&self) -> Vec<Record<'v>> {
        (self.records.iter())
            .map(|record| Record {
                bytes: self.streams.record(record),
                refs_start: record.references & !ID,
                refs_len: record.reference_count,
                space: record.space(),
            })
            .collect()
    }
}

/// One source's facts, each in an exactly sized allocation: those of all
/// sources are live at once until merging ends.
pub struct Facts {
    pub records: Box<[Rec]>,
    pub references: Box<[Reference]>,
    /// Record indices in the scalar merger's order, unless that is their own.
    order: Option<Box<[u32]>>,
    pub hashes: Box<[u64]>,
}
impl Facts {
    /// The index of the record that the scalar merger meets as its `rank`th.
    #[inline]
    pub fn index(&self, rank: usize) -> usize {
        self.order.as_ref().map_or(rank, |order| order[rank] as usize)
    }
}

/// A worker's vectors, reused across sources: they alone grow.
#[derive(Default)]
pub struct Scratch {
    records: Vec<Rec>,
    references: Vec<Reference>,
    hashes: Vec<u64>,
    bytes: Vec<u8>,
}

/// The facts of an object's type stream, or `None` for precompiled types.
pub fn embedded(bytes: &[u8], scratch: &mut Scratch) -> Result<Option<Facts>> {
    ensure!(u32_at(bytes, 0)? == 4, "unsupported CodeView type signature");
    let mut build = Build::new(scratch, Streams::embedded(bytes), Numbering::Embedded);
    let mut at = 4;
    for record in record_iter(&bytes[4..]) {
        let record = record?;
        if is_precompiled_end(record) {
            return Ok(None);
        }
        build.push(record, at, None)?;
        at += record.len();
    }
    build.finish().map(Some)
}

/// The facts of an object's stream whose records were parsed elsewhere.
pub fn parsed(bytes: &[u8], records: &[Record<'_>], references: Box<[Reference]>) -> Result<Facts> {
    let mut at = 4;
    let records: Box<[Rec]> = (records.iter())
        .map(|record| {
            let rec = Rec::new(record, at);
            at += record.bytes.len();
            rec
        })
        .collect::<Result<_>>()?;
    let (order, hashes) = fingerprint(&View {
        records: &records,
        references: &references,
        streams: Streams::embedded(bytes),
        numbering: Numbering::Embedded,
    })?;
    Ok(Facts { records, references, order: Some(order), hashes })
}

/// The facts of a compiler PDB's types and items, slices of `streams`.
pub fn server<'a>(
    streams: Streams<'a>,
    types: impl ExactSizeIterator<Item = &'a [u8]>,
    ids: impl Iterator<Item = &'a [u8]>,
    scratch: &mut Scratch,
) -> Result<Facts> {
    let mut build = Build::new(scratch, streams, Numbering::Server { types: types.len() });
    let at = |stream: &[u8], record: &[u8]| record.as_ptr().addr() - stream.as_ptr().addr();
    for record in types {
        build.push(record, at(streams.types, record), Some(Space::Type))?;
    }
    for record in ids {
        build.push(record, at(streams.ids, record), Some(Space::Id))?;
    }
    build.finish()
}

/// Parses a source's records in type-index order and, for as long as each
/// refers only to earlier ones, as compilers write them, hashes them in the
/// same pass: the scalar merger's postorder is then the input order.
struct Build<'s, 'a> {
    scratch: &'s mut Scratch,
    streams: Streams<'a>,
    numbering: Numbering,
    in_order: bool,
}
impl<'s, 'a> Build<'s, 'a> {
    fn new(scratch: &'s mut Scratch, streams: Streams<'a>, numbering: Numbering) -> Self {
        scratch.records.clear();
        scratch.references.clear();
        scratch.hashes.clear();
        Self { scratch, streams, numbering, in_order: true }
    }

    fn push(&mut self, bytes: &'a [u8], at: usize, expected: Option<Space>) -> Result<()> {
        let record = parse_record(bytes, &mut self.scratch.references)?;
        if let Some(expected) = expected {
            ensure!(record.space == expected, "type-server record is in the wrong TPI/IPI namespace");
        }
        if self.in_order {
            match self.hash(&record)? {
                Some(hash) => self.scratch.hashes.push(hash),
                None => self.in_order = false,
            }
        }
        self.scratch.records.push(Rec::new(&record, at)?);
        Ok(())
    }

    /// `record_hash` of the next record, or nothing at the first reference
    /// that is not a valid backward one; the search then runs, and reports
    /// any error.
    fn hash(&mut self, record: &Record<'_>) -> Result<Option<u64>> {
        let Scratch { records, references, hashes, bytes } = &mut *self.scratch;
        let normalized = if record.bytes.len().is_multiple_of(4) {
            record.bytes
        } else {
            normalized(record.bytes, bytes)?;
            &bytes[..]
        };
        let mut hash = FxHasher::default();
        let mut at = 0;
        for reference in record.references(references) {
            let offset = usize::from(reference.at);
            let Ok(value) = u32_at(record.bytes, offset) else {
                return Ok(None);
            };
            normalized[at..offset].hash(&mut hash);
            (reference.space == Space::Id).hash(&mut hash);
            (value < FIRST).hash(&mut hash);
            if value < FIRST {
                if reference.space != Space::Type && value != 0 {
                    return Ok(None);
                }
                value.hash(&mut hash);
            } else {
                let target = self.numbering.dependency(value, reference.space);
                if records.get(target).is_none_or(|target| target.space() != reference.space) {
                    return Ok(None);
                }
                hashes[target].hash(&mut hash);
            }
            at = offset + 4;
        }
        normalized[at..].hash(&mut hash);
        Ok(Some(finish(hash.finish(), record.space)))
    }

    fn finish(self) -> Result<Facts> {
        let Self { scratch, streams, numbering, in_order } = self;
        let records: Box<[Rec]> = scratch.records.as_slice().into();
        let references: Box<[Reference]> = scratch.references.as_slice().into();
        let (order, hashes) = if in_order {
            (None, scratch.hashes.as_slice().into())
        } else {
            let (order, hashes) =
                fingerprint(&View { records: &records, references: &references, streams, numbering })?;
            (Some(order), hashes)
        };
        Ok(Facts { records, references, order, hashes })
    }
}

pub fn normalized(record: &[u8], bytes: &mut Vec<u8>) -> Result<()> {
    bytes.clear();
    bytes.extend_from_slice(record);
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
    parsed: &View<'_>,
    hashes: &[u64],
    index: usize,
    cycle: &[usize],
    bytes: &mut Vec<u8>,
    hash: &mut FxHasher,
) -> Result<()> {
    let record = &parsed.records[index];
    let source = parsed.streams.record(record);
    let normalized = if source.len().is_multiple_of(4) {
        source
    } else {
        normalized(source, bytes)?;
        &bytes[..]
    };
    let mut at = 0;
    for reference in record.references(parsed.references) {
        let offset = usize::from(reference.at);
        // Length-delimited byte spans preserve field boundaries while
        // replacing local indices with structural target identities.
        normalized[at..offset].hash(hash);
        let value = u32_at(source, reference.at as usize)?;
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

/// Each rank's record, and each record's fingerprint.
type Fingerprints = (Box<[u32]>, Box<[u64]>);

/// Fingerprint every record, and list them in the scalar merger's order:
/// DFS postorder, continued as strongly connected components once a cycle
/// is found. A cycle's records take consecutive ranks in input order, and
/// each one's fingerprint covers the whole cycle and its position in it, so
/// an identical cycle groups as a unit, as the scalar merger's does.
fn fingerprint(parsed: &View<'_>) -> Result<Fingerprints> {
    let mut order = vec![0u32; parsed.records.len()].into_boxed_slice();
    let mut hashes = vec![0u64; parsed.records.len()].into_boxed_slice();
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
    let mut whole = None;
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
                let value = u32_at(parsed.streams.record(record), reference.at as usize)?;
                if value < FIRST {
                    ensure!(reference.space == Space::Type || value == 0, "nonzero simple item ID {value:#x}");
                    continue;
                }
                let target = parsed.numbering.dependency(value, reference.space);
                let target_record = parsed.records.get(target).context("CodeView type index is out of range")?;
                ensure!(target_record.space() == reference.space, "CodeView type/item index namespace mismatch");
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
            hashes[index] = finish(hash.finish(), record.space());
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
        search_components(
            state,
            whole.get_or_insert_with(|| parsed.whole()),
            parsed.references,
            parsed.numbering.id_base(),
            root,
            done,
            |members, cycle| {
                flat.extend_from_slice(members);
                emitted.push((flat.len(), cycle));
                Ok(())
            },
        )?;
        let mut start = 0;
        for &(end, cycle) in &emitted {
            let members = &flat[start..end];
            start = end;
            if cycle {
                let mut unit = FxHasher::default();
                members.len().hash(&mut unit);
                for &member in members {
                    record_hash(parsed, &hashes, member, members, &mut bytes, &mut unit)?;
                }
                let unit = unit.finish();
                for (position, &member) in members.iter().enumerate() {
                    let mut hash = FxHasher::default();
                    (u64::MAX, unit, position).hash(&mut hash);
                    hashes[member] = finish(hash.finish(), parsed.records[member].space());
                }
            } else {
                let mut hash = FxHasher::default();
                record_hash(parsed, &hashes, members[0], &[], &mut bytes, &mut hash)?;
                hashes[members[0]] = finish(hash.finish(), parsed.records[members[0]].space());
            }
            for &member in members {
                emit(member);
                states[member] = 2;
            }
        }
    }
    ensure!(ordered == parsed.records.len(), "CodeView type postorder skipped records");
    Ok((order, hashes))
}
