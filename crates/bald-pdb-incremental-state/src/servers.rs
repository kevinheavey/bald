//! The type maps of compiler PDBs (`/Zi`'s LF_TYPESERVER2), for re-placing
//! patches. Every module naming one PDB shares its map, which can hold
//! hundreds of thousands of indices: it is kept once, in a named stream of
//! the linked PDB, not in each module's state. A patch whose objects'
//! compiler PDB grew merges its new records and appends their indices; what
//! it kept of the stream it does not write again.
//!
//! The stream is chunks of indices, then a directory, then its offset and
//! `MAGIC`. Each compiler PDB's entry names it, its GUID, the counts and
//! digest of its records (`bald_codeview_types::ServerFacts`), and its
//! chunks: of each kind of record (TPI, IPI, converted source names), the
//! indices of a run of them, in order. A compiler PDB's records mostly merge
//! to consecutive indices: a chunk holds each index's difference from the
//! one before, zigzag LEB128, about a quarter of their size.

use anyhow::Context as _;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Merged, Space};
use bald_failure::Failure;

/// The stream's name in the PDB's named-stream map.
pub const STREAM: &str = "/bald-type-servers";
const MAGIC: &[u8; 4] = b"BTS2";

struct Chunk {
    kind: usize,
    first: usize,
    count: usize,
    offset: usize,
    len: usize,
}

pub struct Entry {
    pub path: String,
    pub guid: [u8; 16],
    pub digest: [u8; 16],
    pub counts: [usize; 3],
    chunks: Vec<Chunk>,
}

/// The directory and the only bytes its offsets describe. The old footer
/// is discarded on parse, leaving its space for growing maps.
pub struct Directory {
    entries: Vec<Entry>,
    bytes: Vec<u8>,
    kept: usize,
}

pub struct Update {
    pub bytes: Vec<u8>,
    pub kept: usize,
}

/// Append `indices`, all of `space`, as a chunk's bytes.
fn write_chunk(out: &mut Vec<u8>, indices: &[Index], space: Space) -> Result<(), Failure> {
    let mut previous = i64::from(FIRST);
    for index in indices {
        if index.space != space || index.value < FIRST {
            return Err(Failure::DoesNotFit);
        }
        let delta = i64::from(index.value) - previous;
        previous = i64::from(index.value);
        let mut zigzag = ((delta << 1) ^ (delta >> 63)) as u64;
        while zigzag >= 0x80 {
            out.push(zigzag as u8 | 0x80);
            zigzag >>= 7;
        }
        out.push(zigzag as u8);
    }
    Ok(())
}

/// A chunk's `count` indices of `space`, from its bytes.
fn read_chunk(bytes: &[u8], count: usize, space: Space, out: &mut Vec<Index>) -> Result<(), Failure> {
    let mut previous = i64::from(FIRST);
    let mut at = 0;
    for _ in 0..count {
        let mut zigzag = 0u64;
        let mut shift = 0;
        loop {
            let byte = *bytes.get(at).ok_or(Failure::DoesNotFit)?;
            at += 1;
            zigzag |= u64::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                break;
            }
            shift += 7;
            if shift > 35 {
                return Err(Failure::DoesNotFit);
            }
        }
        previous += (zigzag >> 1) as i64 ^ -((zigzag & 1) as i64);
        out.push(Index {
            space,
            value: u32::try_from(previous).ok().filter(|&value| value >= FIRST).ok_or(Failure::DoesNotFit)?,
        });
    }
    (at == bytes.len()).then_some(()).ok_or(Failure::DoesNotFit)
}

fn put(out: &mut Vec<u8>, value: usize) -> Result<(), Failure> {
    out.extend_from_slice(&u32::try_from(value).map_err(|_| Failure::DoesNotFit)?.to_le_bytes());
    Ok(())
}

/// The stream for the compiler PDBs of the modules `wanted` says a patch
/// may change, or `None` if there are none.
pub fn encode(par: &bald_par::Par, merged: &Merged, wanted: impl Fn(usize) -> bool) -> Option<Vec<u8>> {
    use rayon::prelude::*;
    let mut seen = rustc_hash::FxHashSet::default();
    let servers: Vec<usize> = (merged.servers.iter().enumerate())
        .filter(|(mi, facts)| facts.as_ref().is_some_and(|facts| wanted(*mi) && seen.insert(facts.path.as_str())))
        .map(|(mi, _)| mi)
        .collect();
    // Each compiler PDB's chunks, encoded in parallel: a /Zi link's maps
    // hold tens of millions of indices.
    let encoded: Vec<Option<(Entry, Vec<u8>)>> = par
        .iter(&servers)
        .map(|&mi| {
            let facts = merged.servers[mi].as_ref()?;
            let map = merged.maps.get(mi)?;
            let [types, ids, strings] = facts.counts;
            if map.id_start != Some(types) || map.records.len() != types + ids + strings {
                return None;
            }
            let mut bytes = Vec::new();
            let mut chunks = Vec::new();
            for (kind, (first, count)) in [(0, types), (types, ids), (types + ids, strings)].into_iter().enumerate() {
                let space = if kind == 0 { Space::Type } else { Space::Id };
                let offset = bytes.len();
                write_chunk(&mut bytes, &map.records.own()[first..first + count], space).ok()?;
                chunks.push(Chunk { kind, first: 0, count, offset, len: bytes.len() - offset });
            }
            let entry = Entry {
                path: facts.path.clone(),
                guid: facts.guid,
                digest: facts.digest,
                counts: facts.counts,
                chunks,
            };
            Some((entry, bytes))
        })
        .collect();
    let mut out = Vec::with_capacity(encoded.iter().flatten().map(|(_, bytes)| bytes.len()).sum::<usize>() + 4096);
    let mut entries = Vec::new();
    for (mut entry, bytes) in encoded.into_iter().flatten() {
        entry.chunks.iter_mut().for_each(|chunk| chunk.offset += out.len());
        out.extend_from_slice(&bytes);
        entries.push(entry);
    }
    if entries.is_empty() {
        return None;
    }
    write_directory(&mut out, &entries).ok()?;
    Some(out)
}

fn write_directory(out: &mut Vec<u8>, entries: &[Entry]) -> Result<(), Failure> {
    let at = out.len();
    put(out, entries.len())?;
    for entry in entries {
        put(out, entry.path.len())?;
        out.extend_from_slice(entry.path.as_bytes());
        out.extend_from_slice(&entry.guid);
        out.extend_from_slice(&entry.digest);
        for count in entry.counts {
            put(out, count)?;
        }
        put(out, entry.chunks.len())?;
        for chunk in &entry.chunks {
            for value in [chunk.kind, chunk.first, chunk.count, chunk.offset, chunk.len] {
                put(out, value)?;
            }
        }
    }
    put(out, at)?;
    out.extend_from_slice(MAGIC);
    Ok(())
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Option<&[u8]> {
        let bytes = self.bytes.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(bytes)
    }
    fn num(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }
    fn array(&mut self) -> Option<[u8; 16]> {
        self.take(16)?.try_into().ok()
    }
}

/// The stream's directory, if it is one.
pub fn parse(mut stream: Vec<u8>) -> Option<Directory> {
    let footer = stream.len().checked_sub(8)?;
    if &stream[footer + 4..] != MAGIC {
        return None;
    }
    let at = Le::get_at::<u32>(&stream, footer) as usize;
    let mut reader = Reader { bytes: stream.get(..footer)?, at };
    let count = reader.num()?;
    let mut entries = Vec::with_capacity(count.min(1 << 16));
    for _ in 0..count {
        let len = reader.num()?;
        let path = String::from_utf8(reader.take(len)?.to_vec()).ok()?;
        let guid = reader.array()?;
        let digest = reader.array()?;
        let counts = [reader.num()?, reader.num()?, reader.num()?];
        let chunks = (0..reader.num()?)
            .map(|_| {
                let chunk = Chunk {
                    kind: reader.num()?,
                    first: reader.num()?,
                    count: reader.num()?,
                    offset: reader.num()?,
                    len: reader.num()?,
                };
                let end = chunk.offset.checked_add(chunk.len)?;
                (chunk.kind < 3 && end <= at).then_some(chunk)
            })
            .collect::<Option<Vec<_>>>()?;
        entries.push(Entry { path, guid, digest, counts, chunks });
    }
    if reader.at != footer {
        return None;
    }
    stream.truncate(at);
    Some(Directory { entries, bytes: stream, kept: at })
}

impl Directory {
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// The map of the compiler PDB's records as the entry counts them: TPI,
    /// then IPI and converted names.
    pub fn map(&self, at: usize) -> Option<Map> {
        let entry = self.entries.get(at)?;
        let mut parts: [Vec<Index>; 3] = Default::default();
        for chunk in &entry.chunks {
            let part = &mut parts[chunk.kind];
            if part.len() != chunk.first {
                return None;
            }
            let space = if chunk.kind == 0 { Space::Type } else { Space::Id };
            read_chunk(self.bytes.get(chunk.offset..chunk.offset + chunk.len)?, chunk.count, space, part).ok()?;
        }
        if parts.iter().map(Vec::len).ne(entry.counts) {
            return None;
        }
        let [types, ids, strings] = parts;
        let id_start = types.len();
        let records: Vec<Index> = types.into_iter().chain(ids).chain(strings).collect();
        Some(Map { records: records.into(), id_start: Some(id_start) })
    }

    /// Append just the new indices. If any part fails to encode, roll back
    /// all three parts together, including partially written chunk bytes.
    pub fn append(&mut self, at: usize, map: &Map, counts: [usize; 3], digest: [u8; 16]) -> Result<(), Failure> {
        let entry = self.entries.get_mut(at).ok_or(Failure::DoesNotFit)?;
        let strings = counts[0].checked_add(counts[1]).ok_or(Failure::DoesNotFit)?;
        if map.id_start != Some(counts[0])
            || map.records.len() != strings.checked_add(counts[2]).ok_or(Failure::DoesNotFit)?
            || counts.iter().zip(entry.counts).any(|(&new, old)| new < old)
        {
            return Err(Failure::DoesNotFit);
        }
        if counts == entry.counts {
            return Ok(());
        }
        let previous = (self.bytes.len(), entry.chunks.len());
        for (kind, start) in [0, counts[0], strings].into_iter().enumerate() {
            let first = entry.counts[kind];
            let count = counts[kind] - first;
            if count == 0 {
                continue;
            }
            let space = if kind == 0 { Space::Type } else { Space::Id };
            let offset = self.bytes.len();
            let records = &map.records.own()[start + first..start + counts[kind]];
            if write_chunk(&mut self.bytes, records, space).is_err() {
                self.bytes.truncate(previous.0);
                entry.chunks.truncate(previous.1);
                return Err(Failure::DoesNotFit);
            }
            entry.chunks.push(Chunk { kind, first, count, offset, len: self.bytes.len() - offset });
        }
        entry.counts = counts;
        entry.digest = digest;
        Ok(())
    }

    /// Consume the maps, reusing the original stream allocation. Unchanged
    /// maps need no writes, even to the directory or footer.
    pub fn finish(mut self) -> anyhow::Result<Option<Update>> {
        if self.bytes.len() == self.kept {
            return Ok(None);
        }
        write_directory(&mut self.bytes, &self.entries).ok().context("cannot record the compiler PDB maps")?;
        Ok(Some(Update { bytes: self.bytes, kept: self.kept }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_codeview_types::{Records, ServerFacts};
    use std::sync::Arc;

    fn indices(space: Space, values: std::ops::Range<u32>) -> Vec<Index> {
        values.map(|value| Index { space, value: FIRST + value }).collect()
    }

    #[test]
    fn chunks_round_trip_any_jump() {
        let values = [FIRST, FIRST, FIRST + 1, u32::MAX, FIRST + 3, FIRST + 0x7fff, FIRST + 2, FIRST + 0x40_0000];
        let indices: Vec<Index> = values.iter().map(|&value| Index { space: Space::Id, value }).collect();
        let mut bytes = Vec::new();
        write_chunk(&mut bytes, &indices, Space::Id).unwrap();
        let mut read = Vec::new();
        read_chunk(&bytes, indices.len(), Space::Id, &mut read).unwrap();
        assert_eq!(read, indices);
        // Truncated, padded, or of the other space: no chunk.
        assert!(read_chunk(&bytes[..bytes.len() - 1], indices.len(), Space::Id, &mut Vec::new()).is_err());
        assert!(read_chunk(&[&bytes[..], &[0]].concat(), indices.len(), Space::Id, &mut Vec::new()).is_err());
        assert!(write_chunk(&mut Vec::new(), &indices, Space::Type).is_err());
    }

    #[test]
    fn entries_round_trip_and_grow() {
        let facts = |path: &str, counts| {
            Some(Arc::new(ServerFacts { path: path.into(), guid: [1; 16], age: 1, counts, digest: [2; 16] }))
        };
        let map = |types: u32, ids: u32, strings: u32| {
            let records: Vec<Index> = indices(Space::Type, 0..types)
                .into_iter()
                .chain(indices(Space::Id, 10..10 + ids))
                .chain(indices(Space::Id, 100..100 + strings))
                .collect();
            Map { records: records.into(), id_start: Some(types as usize) }
        };
        let merged = Merged {
            // Embedded modules can lack a server slot entirely, including
            // after the last recorded server.
            maps: vec![map(3, 2, 1), Map::default(), map(3, 2, 1), map(1, 0, 0), Map::default()],
            types: Records::default(),
            ids: Records::default(),
            unusable: Vec::new(),
            servers: vec![facts("a.pdb", [3, 2, 1]), None, facts("a.pdb", [3, 2, 1]), facts("b.pdb", [1, 0, 0])],
        };
        let stream = bald_test_support_par::par(|par| encode(par, &merged, |_| true)).unwrap();
        let mut directory = parse(stream.clone()).unwrap();
        let kept = directory.kept;
        assert_eq!(directory.entries().len(), 2);
        assert_eq!(directory.map(0).unwrap().records, merged.maps[0].records);
        assert_eq!(directory.map(1).unwrap().records, merged.maps[3].records);
        assert!(bald_test_support_par::par(|par| encode(par, &merged, |mi| matches!(mi, 1 | 4))).is_none());

        // Same directory and byte lengths, different maps. Each directory
        // can only read its own stream.
        let mut different = stream.clone();
        different[0] = 2;
        let mut other = parse(different).unwrap();
        assert_ne!(other.map(0).unwrap().records, directory.map(0).unwrap().records);
        let unchanged = other.map(0).unwrap();
        other.append(0, &unchanged, [3, 2, 1], [2; 16]).unwrap();
        assert!(other.finish().unwrap().is_none());

        let grown = map(5, 2, 3);
        // A bad final string follows a valid TPI chunk and a valid string.
        let mut invalid = grown.records.own().to_vec();
        invalid.last_mut().unwrap().space = Space::Type;
        let invalid = Map { records: invalid.into(), id_start: Some(5) };
        assert!(directory.append(0, &invalid, [5, 2, 3], [3; 16]).is_err());
        assert_eq!(directory.bytes.len(), kept);
        assert_eq!(directory.entries()[0].digest, [2; 16]);
        assert_eq!(directory.map(0).unwrap().records, merged.maps[0].records);

        directory.append(0, &grown, [5, 2, 3], [3; 16]).unwrap();
        assert_eq!(directory.map(0).unwrap().records, grown.records);
        let update = directory.finish().unwrap().unwrap();
        assert_eq!(update.kept, kept);
        assert_eq!(&update.bytes[..kept], &stream[..kept]);
        let mut again = parse(update.bytes).unwrap();
        let entry = &again.entries()[0];
        assert_eq!((entry.counts, entry.digest), ([5, 2, 3], [3; 16]));
        assert_eq!(again.map(0).unwrap().records, grown.records);
        assert_eq!(again.map(1).unwrap().records, merged.maps[3].records);
        // A compiler PDB that lost records is another one.
        assert!(again.append(0, &map(4, 2, 3), [4, 2, 3], [0; 16]).is_err());
    }
}
