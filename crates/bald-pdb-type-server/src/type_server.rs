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

    /// Explicit command-line PDBs are registered by GUID, independent of
    /// their replay location or filename. The merger still validates age.
    pub fn resolve_with_inputs(
        &self,
        module: &str,
        output_dir: Option<&Path>,
        inputs: &[([u8; 16], PathBuf)],
    ) -> Result<PathBuf> {
        if let Some((_, path)) = inputs.iter().find(|(guid, _)| *guid == self.guid) {
            return Ok(path.clone());
        }
        self.resolve(module, output_dir, &mut |path| path.is_file())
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

/// `Dependency::resolve_with_inputs`, probing each candidate path once: the
/// objects of one project name one compiler PDB, and a probe per object
/// contends with concurrent links opening that same file.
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
}

/// A TPI or IPI stream's records, kept in the stream they were read from.
#[derive(Default)]
pub struct Records {
    bytes: Vec<u8>,
    ranges: Vec<(u32, u32)>,
}

impl Records {
    fn new(stream: Vec<u8>) -> Result<Self> {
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
}

impl ServerStreams {
    pub fn load(path: &Path) -> Result<Self> {
        let context = || format!("reading type-server `{}`", path.display());
        let file = std::fs::File::open(path).with_context(context)?;
        // SAFETY: as for link inputs, the mapping is only read, and dropped
        // once the streams are copied out of it.
        let map = unsafe { memmap2::Mmap::map(&file) }.with_context(context)?;
        // Read the type and item streams, nearly all of a compiler PDB, from
        // the file into their buffers: copying them out of the mapping would
        // fault in every page of both.
        Self::read_streams(&map, |msf, index| {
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
        })
        .with_context(context)
    }

    pub fn read(bytes: &[u8]) -> Result<Self> {
        Self::read_streams(bytes, |msf, index| msf.stream(index))
    }

    fn read_streams(
        bytes: &[u8],
        mut large: impl FnMut(&msf::Reader<'_>, usize) -> Result<Option<Vec<u8>>>,
    ) -> Result<Self> {
        let msf = msf::Reader::new(bytes)?;
        let info = msf.stream(1)?.context("type-server PDB has no info stream")?;
        let guid = info.get(12..28).context("truncated PDB info GUID")?.try_into().unwrap();
        let age = u32_at(&info, 8)?;
        let types = Records::new(large(&msf, 2)?.context("type-server PDB has no TPI stream")?)?;
        let mut ids = match large(&msf, 4)? {
            Some(stream) if !stream.is_empty() => Records::new(stream)?,
            _ => Records::default(),
        };
        // Linker-produced PDBs can use a /names offset instead of LF_STRING_ID.
        // Convert that source reference back to a normal item dependency before
        // merging, retaining its file and line without stale input module IDs.
        if ids.iter().any(|r| u16_at(r, 2).ok() == Some(0x1607)) {
            let names_index = named_stream(&info, b"/names")?.context("type-server PDB has no /names stream")?;
            let names = msf.stream(names_index)?.context("type-server /names stream is absent")?;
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
        Ok(Self { guid, age, types, ids })
    }

    /// Parse every TPI then IPI record, checking each is in its stream's
    /// namespace.
    pub fn parse_records<'a>(&'a self, references: &mut Vec<Reference>) -> Result<Vec<Record<'a>>> {
        parse_records(self.types.iter(), self.ids.iter(), references)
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
    pub fn load(path: &Path) -> Result<Self> {
        Ok(Self::from_streams(ServerStreams::load(path)?))
    }

    /// Parse every TPI then IPI record, checking each is in its stream's
    /// namespace.
    pub fn parse_records<'a>(&'a self, references: &mut Vec<Reference>) -> Result<Vec<Record<'a>>> {
        parse_records(self.types.iter().map(Vec::as_slice), self.ids.iter().map(Vec::as_slice), references)
    }

    pub fn read(bytes: &[u8]) -> Result<Self> {
        Ok(Self::from_streams(ServerStreams::read(bytes)?))
    }

    fn from_streams(streams: ServerStreams) -> Self {
        Self {
            guid: streams.guid,
            age: streams.age,
            types: streams.types.iter().map(<[u8]>::to_vec).collect(),
            ids: streams.ids.iter().map(<[u8]>::to_vec).collect(),
        }
    }
}

fn named_stream(info: &[u8], wanted: &[u8]) -> Result<Option<usize>> {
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
    for _ in 0..entries {
        let offset = u32_at(info, at)? as usize;
        let stream = u32_at(info, at + 4)? as usize;
        let end = cstring_end(strings, offset)?;
        if &strings[offset..end - 1] == wanted {
            return Ok(Some(stream));
        }
        at += 8;
    }
    Ok(None)
}
