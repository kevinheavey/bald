//! Compiler PDB dependencies (LF_TYPESERVER2). Type and item indices in these
//! files are independent; unlike embedded .debug$T they cannot share a map.

use crate::{
    msf,
    types::{FIRST, Record, Reference, Space, cstring_end, parse_record, record_iter, records, u16_at, u32_at},
};
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};

pub struct Dependency<'a> {
    pub guid: [u8; 16],
    pub age: u32,
    pub name: &'a str,
}

impl<'a> Dependency<'a> {
    pub fn parse(section: &'a [u8]) -> Result<Option<Self>> {
        if section.len() < 8 || u16_at(section, 6)? != 0x1515 {
            return Ok(None);
        }
        ensure!(u32_at(section, 0)? == 4, "unsupported CodeView type signature");
        let recs = records(&section[4..])?;
        ensure!(recs.len() == 1, "LF_TYPESERVER2 must be the only object type record");
        let rec = recs[0];
        let guid = rec.get(4..20).context("truncated type-server GUID")?.try_into().unwrap();
        let age = u32_at(rec, 20)?;
        let end = cstring_end(rec, 24)?;
        let name = std::str::from_utf8(&rec[24..end - 1]).context("type-server path is not UTF-8")?;
        ensure!(!name.is_empty(), "empty type-server PDB path");
        Ok(Some(Self { guid, age, name }))
    }

    fn resolve(
        &self,
        module: &str,
        output_dir: Option<&Path>,
        is_file: &mut dyn FnMut(&Path) -> bool,
    ) -> Result<PathBuf> {
        self.search_paths(module, output_dir).into_iter().find(|p| is_file(p))
            .with_context(|| format!("type-server PDB `{}` was not found at its recorded path, beside `{module}`, or in the output directory", self.name))
    }

    pub fn search_paths(&self, module: &str, output_dir: Option<&Path>) -> Vec<PathBuf> {
        let file = self.name.rsplit(['/', '\\']).next().unwrap();
        // An archive member is named `archive(member)`.
        let object =
            module.strip_suffix(')').and_then(|named| named.rsplit_once('(')).map_or(module, |(archive, _)| archive);
        let parent = object.rfind(['/', '\\']).map_or("", |at| &object[..=at]);
        let mut candidates = vec![PathBuf::from(self.name), PathBuf::from(format!("{parent}{file}"))];
        if let Some(dir) = output_dir {
            candidates.push(dir.join(file));
        }
        candidates
    }

    pub fn validate(&self, guid: [u8; 16], age: u32) -> Result<()> {
        ensure!(guid == self.guid, "type-server PDB GUID does not match LF_TYPESERVER2");
        // /Zi appends records as additional objects compile into the same PDB.
        // Earlier objects legitimately name an older age of the current file.
        ensure!(age >= self.age, "type-server PDB age {age} precedes required age {}", self.age);
        Ok(())
    }
}

/// Resolve explicit PDB inputs by GUID and probe each candidate path once.
/// Many objects can name the same compiler PDB, and a probe per object
/// contends with concurrent links opening that file.
#[derive(Default)]
pub struct Resolutions(FxHashMap<PathBuf, bool>);

impl Resolutions {
    pub fn resolve(
        &mut self,
        dependency: &Dependency<'_>,
        module: &str,
        output_dir: Option<&Path>,
        inputs: &[([u8; 16], PathBuf)],
    ) -> Result<PathBuf> {
        if let Some((_, path)) = inputs.iter().find(|(guid, _)| *guid == dependency.guid) {
            return Ok(path.clone());
        }
        dependency
            .resolve(module, output_dir, &mut |path| *self.0.entry(path.to_owned()).or_insert_with(|| path.is_file()))
    }
}

pub struct Server {
    pub guid: [u8; 16],
    pub age: u32,
    pub types: Vec<Vec<u8>>,
    pub ids: Vec<Vec<u8>>,
    pub facts: Facts,
}

/// What a re-placing patch needs to know a compiler PDB only grew: its
/// records' counts, and a digest of them. A compiler appends to its PDB as
/// it compiles more objects, and every index it gave stays.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    /// TPI records, IPI records, and the LF_STRING_ID records reading adds
    /// for LF_UDT_MOD_SRC_LINE source names, which follow the IPI's.
    pub counts: [usize; 3],
    /// Of the first `counts` records of each kind, the IPI's as the file
    /// has them.
    pub digest: [u8; 16],
}

impl Facts {
    fn record(self, path: &Path, guid: [u8; 16], age: u32) -> crate::types::ServerFacts {
        crate::types::ServerFacts {
            path: path.to_string_lossy().into_owned(),
            guid,
            age,
            counts: self.counts,
            digest: self.digest,
        }
    }
}

fn digest(parts: &[u8]) -> [u8; 16] {
    twox_hash::XxHash3_128::oneshot(parts).to_le_bytes()
}

/// A TPI or IPI stream's records, kept in the stream they were read from.
#[derive(Default)]
pub struct Records {
    bytes: Vec<u8>,
    ranges: Vec<(u32, u32)>,
}

impl Records {
    pub(super) fn new(stream: Vec<u8>) -> Result<Self> {
        ensure!(u32_at(&stream, 0)? == 20040203, "unsupported type-server TPI/IPI version");
        let header = u32_at(&stream, 4)? as usize;
        ensure!(header >= 56 && header <= stream.len(), "invalid TPI/IPI header size");
        let first = u32_at(&stream, 8)?;
        let end = u32_at(&stream, 12)?;
        ensure!(first == FIRST && end >= first, "invalid TPI/IPI index range");
        let size = u32_at(&stream, 16)? as usize;
        ensure!(size <= stream.len() - header, "truncated TPI/IPI records");
        ensure!(u32::try_from(stream.len()).is_ok(), "TPI/IPI stream exceeds 4 GiB");
        // The header gives the count: size the table exactly, with no
        // intermediate list of record slices for millions of records.
        let count = (end - first) as usize;
        // Every record is at least 4 bytes, so a larger count is corrupt and
        // must not size the table.
        ensure!(count <= size / 4, "TPI/IPI record count mismatch");
        let mut ranges = Vec::with_capacity(count);
        let mut at = header;
        for record in record_iter(&stream[header..header + size]) {
            let start = at;
            at += record?.len();
            ensure!(ranges.len() < count, "TPI/IPI record count mismatch");
            ranges.push((start as u32, at as u32));
        }
        ensure!(ranges.len() == count, "TPI/IPI record count mismatch");
        Ok(Self { bytes: stream, ranges })
    }

    pub fn len(&self) -> usize {
        self.ranges.len()
    }

    /// The stream that the records are slices of.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    pub fn get(&self, index: usize) -> &[u8] {
        let (start, end) = self.ranges[index];
        &self.bytes[start as usize..end as usize]
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        self.ranges.iter().map(|&(start, end)| &self.bytes[start as usize..end as usize])
    }

    /// A digest of the first `count` records' bytes.
    fn prefix_digest(&self, count: usize) -> [u8; 16] {
        let start = self.ranges.first().map_or(0, |range| range.0 as usize);
        let end = count.checked_sub(1).map_or(start, |last| self.ranges[last].1 as usize);
        let mut parts = digest(&self.bytes[start..end]).to_vec();
        parts.extend_from_slice(&(count as u64).to_le_bytes());
        digest(&parts)
    }

    fn push(&mut self, record: &[u8]) -> Result<()> {
        let start = u32::try_from(self.bytes.len()).context("type-server records exceed 4 GiB")?;
        self.bytes.extend_from_slice(record);
        let end = u32::try_from(self.bytes.len()).context("type-server records exceed 4 GiB")?;
        self.ranges.push((start, end));
        Ok(())
    }
}

/// `Server`'s content without a copy of each record: each stream is read
/// once into one buffer. For merges that read many large compiler PDBs.
pub struct ServerStreams {
    pub guid: [u8; 16],
    pub age: u32,
    pub types: Records,
    pub ids: Records,
    pub facts: Facts,
}

impl ServerStreams {
    /// Record the validated server identity together with its own prefix digest.
    pub fn recorded_facts(&self, path: &Path) -> crate::types::ServerFacts {
        self.facts.record(path, self.guid, self.age)
    }

    pub fn load(par: &bald_par::Par, path: &Path) -> Result<Self> {
        let context = || format!("reading type-server `{}`", path.display());
        let file = std::fs::File::open(path).with_context(context)?;
        // SAFETY: as for link inputs, the mapping is only read, and dropped
        // once the streams are copied out of it.
        let map = unsafe { memmap2::Mmap::map(&file) }.with_context(context)?;
        // Read the type and item streams, nearly all of a compiler PDB, from
        // the file into their buffers: copying them out of the mapping would
        // fault in every page of both.
        Self::read_streams(
            par,
            &map,
            |msf, index| {
                let Some(runs) = msf.stream_runs(index) else {
                    return Ok(None);
                };
                let mut stream = vec![0; runs.iter().map(|run| run.1).sum()];
                let mut at = 0;
                for (offset, length) in runs {
                    read_exact_at(&file, &mut stream[at..at + length], offset as u64)?;
                    at += length;
                }
                Ok(Some(stream))
            },
            None,
        )
        .with_context(context)
    }

    pub fn read(par: &bald_par::Par, bytes: &[u8]) -> Result<Self> {
        Self::read_streams(par, bytes, |msf, index| msf.stream(par, index), None)
    }

    /// `read`, and the digest `Facts` would have for its first `counts`
    /// records, if it has as many.
    pub fn read_prefix(par: &bald_par::Par, bytes: &[u8], counts: [usize; 3]) -> Result<(Self, Option<[u8; 16]>)> {
        let mut prefix = None;
        let streams = Self::read_streams(par, bytes, |msf, index| msf.stream(par, index), Some((counts, &mut prefix)))?;
        Ok((streams, prefix))
    }

    fn read_streams(
        par: &bald_par::Par,
        bytes: &[u8],
        mut large: impl FnMut(&msf::Reader<'_>, usize) -> Result<Option<Vec<u8>>>,
        prefix: Option<([usize; 3], &mut Option<[u8; 16]>)>,
    ) -> Result<Self> {
        let msf = msf::Reader::new(bytes)?;
        let info = msf.stream(par, 1)?.context("type-server PDB has no info stream")?;
        let guid = info.get(12..28).context("truncated PDB info GUID")?.try_into().unwrap();
        let age = u32_at(&info, 8)?;
        let types = Records::new(large(&msf, 2)?.context("type-server PDB has no TPI stream")?)?;
        let mut ids = match large(&msf, 4)? {
            Some(stream) if !stream.is_empty() => Records::new(stream)?,
            _ => Records::default(),
        };
        // The IPI records as the file has them: converting source names
        // below rewrites them in place.
        let raw_ids = ids.len();
        let full = [types.prefix_digest(types.len()), ids.prefix_digest(raw_ids)];
        let raw = prefix.as_ref().map(|(counts, _)| {
            (counts[0] <= types.len() && counts[1] <= raw_ids)
                .then(|| [types.prefix_digest(counts[0]), ids.prefix_digest(counts[1])])
        });
        // Linker-produced PDBs can use a /names offset instead of LF_STRING_ID.
        // Convert that source reference back to a normal item dependency before
        // merging, retaining its file and line without stale input module IDs.
        if ids.iter().any(|r| u16_at(r, 2).ok() == Some(0x1607)) {
            let names_index = named_stream(&info, b"/names")?.context("type-server PDB has no /names stream")?;
            let names = msf.stream(par, names_index)?.context("type-server /names stream is absent")?;
            ensure!(u32_at(&names, 0)? == 0xeffeeffe && u32_at(&names, 4)? == 1, "unsupported PDB /names format");
            let size = u32_at(&names, 8)? as usize;
            let strings = names
                .get(12..12usize.checked_add(size).context("PDB /names size overflow")?)
                .context("truncated PDB /names strings")?;
            let mut strings_to_ids = FxHashMap::default();
            let count = ids.len();
            for i in 0..count {
                if u16_at(ids.get(i), 2)? != 0x1607 {
                    continue;
                }
                ensure!(ids.get(i).len() >= 18, "truncated LF_UDT_MOD_SRC_LINE");
                let offset = u32_at(ids.get(i), 8)?;
                let id = if let Some(&id) = strings_to_ids.get(&offset) {
                    id
                } else {
                    let start = offset as usize;
                    let end = cstring_end(strings, start)?;
                    let mut rec = vec![0; 8];
                    Le::put_at::<u16>(&mut rec, 2, 0x1605);
                    rec.extend_from_slice(&strings[start..end]);
                    for n in (1..=(4 - rec.len() % 4) % 4).rev() {
                        rec.push(0xf0 + n as u8);
                    }
                    let length = u16::try_from(rec.len() - 2)
                        .map_err(|error| int_context(error, "type-server source path is too long"))?;
                    Le::put_at::<u16>(&mut rec, 0, length);
                    let id = FIRST.checked_add(u32::try_from(ids.len())?).context("type-server ID overflow")?;
                    ids.push(&rec)?;
                    strings_to_ids.insert(offset, id);
                    id
                };
                // Rewrite as LF_UDT_SRC_LINE in place, within the record's own bytes.
                let (start, _) = ids.ranges[i];
                ids.ranges[i].1 = start + 16;
                let record = &mut ids.bytes[start as usize..start as usize + 16];
                Le::put_at::<u16>(record, 0, 14);
                Le::put_at::<u16>(record, 2, 0x1606);
                Le::put_at::<u32>(record, 8, id);
            }
        }
        // The converted names' records, in the order the IPI's first name them.
        let strings = ids.len() - raw_ids;
        let digest_of = |[types, items]: [[u8; 16]; 2], count: usize| {
            let names: Vec<u8> = (raw_ids..raw_ids + count).flat_map(|i| ids.get(i).iter().copied()).collect();
            digest(&[&types[..], &items[..], &digest(&names)[..], &(count as u64).to_le_bytes()].concat())
        };
        let facts = Facts { counts: [types.len(), raw_ids, strings], digest: digest_of(full, strings) };
        if let (Some((counts, out)), Some(raw)) = (prefix, raw) {
            *out = raw.filter(|_| counts[2] <= strings).map(|raw| digest_of(raw, counts[2]));
        }
        Ok(Self { guid, age, types, ids, facts })
    }
}

fn read_exact_at(file: &std::fs::File, mut buffer: &mut [u8], mut offset: u64) -> Result<()> {
    while !buffer.is_empty() {
        #[cfg(windows)]
        let read = std::os::windows::fs::FileExt::seek_read(file, buffer, offset)?;
        #[cfg(unix)]
        let read = std::os::unix::fs::FileExt::read_at(file, buffer, offset)?;
        ensure!(read != 0, "type-server PDB ends inside a stream");
        buffer = &mut buffer[read..];
        offset += read as u64;
    }
    Ok(())
}

fn parse_records<'a>(
    types: impl Iterator<Item = &'a [u8]>,
    ids: impl Iterator<Item = &'a [u8]>,
    references: &mut Vec<Reference>,
) -> Result<Vec<Record<'a>>> {
    types
        .map(|bytes| (bytes, Space::Type))
        .chain(ids.map(|bytes| (bytes, Space::Id)))
        .map(|(bytes, expected)| {
            let record = parse_record(bytes, references)?;
            ensure!(record.space == expected, "type-server record is in the wrong TPI/IPI namespace");
            Ok(record)
        })
        .collect()
}

impl Server {
    /// Record the validated server identity together with its own prefix digest.
    pub fn recorded_facts(&self, path: &Path) -> crate::types::ServerFacts {
        self.facts.record(path, self.guid, self.age)
    }

    pub fn load(par: &bald_par::Par, path: &Path) -> Result<Self> {
        Ok(Self::from_streams(ServerStreams::load(par, path)?))
    }

    /// Parse every TPI then IPI record, checking each is in its stream's
    /// namespace.
    pub fn parse_records<'a>(&'a self, references: &mut Vec<Reference>) -> Result<Vec<Record<'a>>> {
        parse_records(self.types.iter().map(Vec::as_slice), self.ids.iter().map(Vec::as_slice), references)
    }

    pub fn read(par: &bald_par::Par, bytes: &[u8]) -> Result<Self> {
        Ok(Self::from_streams(ServerStreams::read(par, bytes)?))
    }

    /// Read the identity of an explicitly supplied type server. Type records
    /// are read only if an input object actually references this server.
    pub fn read_guid(par: &bald_par::Par, bytes: &[u8]) -> Result<[u8; 16]> {
        let msf = msf::Reader::new(bytes)?;
        let info = msf.stream(par, 1)?.context("type-server PDB has no info stream")?;
        Ok(info.get(12..28).context("truncated PDB info GUID")?.try_into().unwrap())
    }

    fn from_streams(streams: ServerStreams) -> Self {
        Self {
            guid: streams.guid,
            age: streams.age,
            types: streams.types.iter().map(<[u8]>::to_vec).collect(),
            ids: streams.ids.iter().map(<[u8]>::to_vec).collect(),
            facts: streams.facts,
        }
    }
}

/// The stream a PDB info stream (`info`) names `name`, if any.
pub fn named_stream(mut info: &[u8], name: &[u8]) -> Result<Option<usize>> {
    for entry in read_named_streams(&mut info)? {
        let (key, stream) = entry?;
        if key == name {
            return Ok(Some(stream as usize));
        }
    }
    Ok(None)
}

/// Iterate the named-stream map and leave the format-specific feature words in the slice.
pub fn read_named_streams<'a>(input: &mut &'a [u8]) -> Result<impl Iterator<Item = Result<(&'a [u8], u32)>>> {
    let info = *input;
    let size = u32_at(info, 28)? as usize;
    let end = 32usize.checked_add(size).context("PDB named-stream strings size overflow")?;
    let strings = info.get(32..end).context("truncated PDB named-stream strings")?;
    let entries = u32_at(info, end)? as usize;
    let capacity = u32_at(info, end + 4)? as usize;
    ensure!(entries <= capacity, "invalid PDB named-stream hash size");
    let mut at = end + 8;
    let words = u32_at(info, at)? as usize;
    at += 4;
    ensure!(
        words <= capacity.div_ceil(32) && words <= info.len().saturating_sub(at) / 4,
        "invalid PDB named-stream bit vector"
    );
    let mut present = 0usize;
    for i in 0..words {
        present += u32_at(info, at + i * 4)?.count_ones() as usize;
    }
    ensure!(present == entries, "PDB named-stream present count mismatch");
    at += words * 4;
    let deleted = u32_at(info, at)? as usize;
    at += 4;
    ensure!(
        deleted <= capacity.div_ceil(32) && deleted <= info.len().saturating_sub(at) / 4,
        "invalid PDB named-stream deleted vector"
    );
    at += deleted * 4;
    ensure!(entries <= info.len().saturating_sub(at) / 8, "truncated PDB named-stream entries");
    let (rows, rest) = info[at..].split_at(entries * 8);
    *input = rest;
    Ok(rows.as_chunks::<8>().0.iter().map(|row| {
        let offset = u32_at(row, 0)? as usize;
        let end = cstring_end(strings, offset)?;
        Ok((&strings[offset..end - 1], u32_at(row, 4)?))
    }))
}

/// A TPI/IPI header's index range cannot size the record table beyond what
/// its records could hold.
#[test]
fn an_oversized_type_index_range_is_refused_before_allocating() {
    let mut stream = vec![0; 56];
    for (at, value) in [(0, 20040203), (4, 56), (8, FIRST), (12, u32::MAX)] {
        stream[at..at + 4].copy_from_slice(&u32::to_le_bytes(value));
    }
    let error = Records::new(stream).err().unwrap();
    assert!(error.to_string().contains("record count mismatch"), "{error}");
}
