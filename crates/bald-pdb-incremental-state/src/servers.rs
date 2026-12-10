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
//! indices of a run of them, in order.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Merged, Space};

/// The stream's name in the PDB's named-stream map.
pub const STREAM: &str = "/bald-type-servers";
const MAGIC: &[u8; 4] = b"BTS1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    pub kind: usize,
    pub first: usize,
    pub count: usize,
    pub offset: usize,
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

fn put(out: &mut Vec<u8>, value: usize) -> Option<()> {
    out.extend_from_slice(&u32::try_from(value).ok()?.to_le_bytes());
    Some(())
}

/// The stream for the compiler PDBs of the modules `wanted` says a patch
/// may change, or `None` if there are none.
pub fn encode(merged: &Merged, wanted: impl Fn(usize) -> bool) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut directory = Directory::default();
    let mut seen = rustc_hash::FxHashSet::default();
    for (mi, facts) in merged.servers.iter().enumerate() {
        let Some(facts) = facts else { continue };
        if !wanted(mi) || !seen.insert(facts.path.as_str()) {
            continue;
        }
        let map = merged.maps.get(mi)?;
        let [types, ids, strings] = facts.counts;
        if map.id_start != Some(types) || map.records.len() != types + ids + strings {
            continue;
        }
        let mut chunks = Vec::new();
        for (kind, (first, count)) in [(0, types), (types, ids), (types + ids, strings)].into_iter().enumerate() {
            let space = if kind == 0 { Space::Type } else { Space::Id };
            chunks.push(Chunk { kind, first: 0, count, offset: out.len() });
            for index in &map.records[first..first + count] {
                if index.space != space || index.value < FIRST {
                    return None;
                }
                out.extend_from_slice(&index.value.to_le_bytes());
            }
        }
        directory.entries.push(Entry {
            path: facts.path.clone(),
            guid: facts.guid,
            digest: facts.digest,
            counts: facts.counts,
            chunks,
        });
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
            for value in [chunk.kind, chunk.first, chunk.count, chunk.offset] {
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
                let chunk =
                    Chunk { kind: reader.num()?, first: reader.num()?, count: reader.num()?, offset: reader.num()? };
                let end = chunk.offset.checked_add(chunk.count.checked_mul(4)?)?;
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
            let bytes = stream.get(chunk.offset..chunk.offset + chunk.count * 4)?;
            part.extend(bytes.as_chunks::<4>().0.iter().map(|value| Index { space, value: u32::from_le_bytes(*value) }));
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
        entry.chunks.push(Chunk { kind, first: old, count: counts[kind] - old, offset: directory.at + out.len() });
        for index in &map.records[starts[kind] + old..starts[kind] + counts[kind]] {
            if index.space != space || index.value < FIRST {
                return None;
            }
            out.extend_from_slice(&index.value.to_le_bytes());
        }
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
