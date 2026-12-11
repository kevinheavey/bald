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

use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Merged, Space};

/// The stream's name in the PDB's named-stream map.
pub const STREAM: &str = "/bald-type-servers";
const MAGIC: &[u8; 4] = b"BTS2";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    pub kind: usize,
    pub first: usize,
    pub count: usize,
    pub offset: usize,
    /// Its bytes.
    pub len: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub path: String,
    pub guid: [u8; 16],
    pub digest: [u8; 16],
    pub counts: [usize; 3],
    pub chunks: Vec<Chunk>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Directory {
    pub entries: Vec<Entry>,
    /// Where the directory starts: chunks end there.
    pub at: usize,
}

/// Append `indices`, all of `space`, as a chunk's bytes.
fn write_chunk(out: &mut Vec<u8>, indices: &[Index], space: Space) -> Option<()> {
    let mut previous = i64::from(FIRST);
    for index in indices {
        if index.space != space || index.value < FIRST {
            return None;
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
    Some(())
}

/// A chunk's `count` indices of `space`, from its bytes.
fn read_chunk(bytes: &[u8], count: usize, space: Space, out: &mut Vec<Index>) -> Option<()> {
    let mut previous = i64::from(FIRST);
    let mut at = 0;
    for _ in 0..count {
        let mut zigzag = 0u64;
        let mut shift = 0;
        loop {
            let byte = *bytes.get(at)?;
            at += 1;
            zigzag |= u64::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                break;
            }
            shift += 7;
            if shift > 35 {
                return None;
            }
        }
        previous += (zigzag >> 1) as i64 ^ -((zigzag & 1) as i64);
        out.push(Index { space, value: u32::try_from(previous).ok().filter(|&value| value >= FIRST)? });
    }
    (at == bytes.len()).then_some(())
}

fn put(out: &mut Vec<u8>, value: usize) -> Option<()> {
    out.extend_from_slice(&u32::try_from(value).ok()?.to_le_bytes());
    Some(())
}

/// The stream for the compiler PDBs of the modules `wanted` says a patch
/// may change, or `None` if there are none.
pub fn encode(merged: &Merged, wanted: impl Fn(usize) -> bool) -> Option<Vec<u8>> {
    use rayon::prelude::*;
    let mut seen = rustc_hash::FxHashSet::default();
    let servers: Vec<usize> = (merged.servers.iter().enumerate())
        .filter(|(mi, facts)| facts.as_ref().is_some_and(|facts| wanted(*mi) && seen.insert(facts.path.as_str())))
        .map(|(mi, _)| mi)
        .collect();
    // Each compiler PDB's chunks, encoded in parallel: a /Zi link's maps
    // hold tens of millions of indices.
    let encoded: Vec<Option<(Entry, Vec<u8>)>> = bald_par::temp_root(|par| {
        par.iter(&servers)
            .map(|&mi| {
                let facts = merged.servers[mi].as_ref()?;
                let map = merged.maps.get(mi)?;
                let [types, ids, strings] = facts.counts;
                if map.id_start != Some(types) || map.records.len() != types + ids + strings {
                    return None;
                }
                let mut bytes = Vec::new();
                let mut chunks = Vec::new();
                for (kind, (first, count)) in [(0, types), (types, ids), (types + ids, strings)].into_iter().enumerate()
                {
                    let space = if kind == 0 { Space::Type } else { Space::Id };
                    let offset = bytes.len();
                    write_chunk(&mut bytes, &map.records[first..first + count], space)?;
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
            .collect()
    });
    let mut out = Vec::with_capacity(encoded.iter().flatten().map(|(_, bytes)| bytes.len()).sum::<usize>() + 4096);
    let mut directory = Directory::default();
    for (mut entry, bytes) in encoded.into_iter().flatten() {
        entry.chunks.iter_mut().for_each(|chunk| chunk.offset += out.len());
        out.extend_from_slice(&bytes);
        directory.entries.push(entry);
    }
    if directory.entries.is_empty() {
        return None;
    }
    directory.at = out.len();
    write_directory(&mut out, &directory)?;
    Some(out)
}

fn write_directory(out: &mut Vec<u8>, directory: &Directory) -> Option<()> {
    let at = out.len();
    put(out, directory.entries.len())?;
    for entry in &directory.entries {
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
    Some(())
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
pub fn parse(stream: &[u8]) -> Option<Directory> {
    let footer = stream.len().checked_sub(8)?;
    if &stream[footer + 4..] != MAGIC {
        return None;
    }
    let at = Le::get_at::<u32>(stream, footer) as usize;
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
    (reader.at == footer).then_some(Directory { entries, at })
}

impl Entry {
    /// The map of the compiler PDB's records as the entry counts them: TPI,
    /// then IPI and converted names.
    pub fn map(&self, stream: &[u8]) -> Option<Map> {
        let mut parts: [Vec<Index>; 3] = Default::default();
        for chunk in &self.chunks {
            let part = &mut parts[chunk.kind];
            if part.len() != chunk.first {
                return None;
            }
            let space = if chunk.kind == 0 { Space::Type } else { Space::Id };
            read_chunk(stream.get(chunk.offset..chunk.offset + chunk.len)?, chunk.count, space, part)?;
        }
        if parts.iter().map(Vec::len).ne(self.counts) {
            return None;
        }
        let [types, ids, strings] = parts;
        let id_start = types.len();
        let records: Vec<Index> = types.into_iter().chain(ids).chain(strings).collect();
        Some(Map { records: records.into(), id_start: Some(id_start) })
    }
}

/// Grow `directory`'s entry `at` to the compiler PDB `map` is of, whose
/// first records are the entry's: returns the chunk of its new indices,
/// which the stream gains where its chunks end. `finish` then writes the
/// directory after them.
pub fn append(
    directory: &mut Directory,
    at: usize,
    map: &Map,
    counts: [usize; 3],
    digest: [u8; 16],
) -> Option<Vec<u8>> {
    let entry = directory.entries.get_mut(at)?;
    let id_start = map.id_start?;
    if id_start != counts[0] || map.records.len() != counts.iter().sum::<usize>() {
        return None;
    }
    let mut out = Vec::new();
    let starts = [0, counts[0], counts[0] + counts[1]];
    for kind in 0..3 {
        let old = entry.counts[kind];
        if counts[kind] < old {
            return None;
        }
        if counts[kind] == old {
            continue;
        }
        let space = if kind == 0 { Space::Type } else { Space::Id };
        let offset = out.len();
        write_chunk(&mut out, &map.records[starts[kind] + old..starts[kind] + counts[kind]], space)?;
        let (first, count, len) = (old, counts[kind] - old, out.len() - offset);
        entry.chunks.push(Chunk { kind, first, count, offset: directory.at + offset, len });
    }
    entry.counts = counts;
    entry.digest = digest;
    directory.at += out.len();
    Some(out)
}

/// The directory and footer, which follow the chunks at `directory.at`.
pub fn finish(directory: &Directory) -> Option<Vec<u8>> {
    let mut tail = Vec::new();
    write_directory(&mut tail, directory)?;
    // The directory's offset is the stream's, not the tail's.
    let footer = tail.len() - 8;
    tail[footer..footer + 4].copy_from_slice(&u32::try_from(directory.at).ok()?.to_le_bytes());
    Some(tail)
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
        assert!(read_chunk(&bytes[..bytes.len() - 1], indices.len(), Space::Id, &mut Vec::new()).is_none());
        assert!(read_chunk(&[&bytes[..], &[0]].concat(), indices.len(), Space::Id, &mut Vec::new()).is_none());
        assert!(write_chunk(&mut Vec::new(), &indices, Space::Type).is_none());
    }

    #[test]
    fn entries_round_trip_and_grow() {
        let facts = |path: &str, counts| {
            Some(Arc::new(ServerFacts { path: path.into(), guid: [1; 16], counts, digest: [2; 16] }))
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
            maps: vec![map(3, 2, 1), Map::default(), map(3, 2, 1), map(1, 0, 0)],
            types: Records::default(),
            ids: Records::default(),
            unusable: Vec::new(),
            servers: vec![facts("a.pdb", [3, 2, 1]), None, facts("a.pdb", [3, 2, 1]), facts("b.pdb", [1, 0, 0])],
        };
        let stream = encode(&merged, |_| true).unwrap();
        let mut directory = parse(&stream).unwrap();
        assert_eq!(directory.entries.len(), 2);
        assert_eq!(directory.entries[0].map(&stream).unwrap().records, merged.maps[0].records);
        assert_eq!(directory.entries[1].map(&stream).unwrap().records, merged.maps[3].records);
        assert!(encode(&merged, |mi| mi == 1).is_none());

        let grown = map(5, 2, 3);
        let chunk = append(&mut directory, 0, &grown, [5, 2, 3], [3; 16]).unwrap();
        let old_at = parse(&stream).unwrap().at;
        let stream = [&stream[..old_at], &chunk[..], &finish(&directory).unwrap()[..]].concat();
        let again = parse(&stream).unwrap();
        assert_eq!(again, directory);
        let entry = &again.entries[0];
        assert_eq!((entry.counts, entry.digest), ([5, 2, 3], [3; 16]));
        assert_eq!(entry.map(&stream).unwrap().records, grown.records);
        assert_eq!(again.entries[1].map(&stream).unwrap().records, merged.maps[3].records);
        // A compiler PDB that lost records is another one.
        assert!(append(&mut directory.clone(), 0, &map(4, 2, 3), [4, 2, 3], [0; 16]).is_none());
    }
}
