//! MSVC x64 IFC 0.44 header-unit types. Each needed partition is loaded once.
use anyhow::{Context, Result, bail, ensure};
use bald_codeview_types::{FIRST, Index, Table, merge_records, parse_record, record_iter, u32_at};
use rustc_hash::FxHashMap;
use std::{
    collections::hash_map::Entry,
    path::{Path, PathBuf},
};

pub const LEAF: u16 = 0x1522;
type Digest = [u8; 32];

#[derive(Debug)]
struct Blob {
    path: PathBuf,
    bytes: Box<[u8]>,
}

#[derive(Debug, Default)]
pub struct Inputs(FxHashMap<Digest, Blob>);

struct Placeholder<'a> {
    index: usize,
    digest: Digest,
    header: &'a str,
}

pub fn is_placeholder(record: &[u8]) -> bool {
    record.get(2..4) == Some(&LEAF.to_le_bytes())
}

fn placeholder(record: &[u8]) -> Result<Placeholder<'_>> {
    ensure!(record.get(4..6) == Some(&2u16.to_le_bytes()), "unsupported LF_IFC_RECORD version");
    let digest = record.get(10..42).context("truncated LF_IFC_RECORD digest")?.try_into().unwrap();
    let path = record.get(42..).context("truncated LF_IFC_RECORD header name")?;
    let end = path.iter().position(|&byte| byte == 0).context("unterminated LF_IFC_RECORD header name")?;
    let header = std::str::from_utf8(&path[..end]).context("LF_IFC_RECORD header name is not UTF-8")?;
    let index = u32_at(record, 6)?.checked_sub(FIRST).context("invalid IFC debug type index")? as usize;
    Ok(Placeholder { index, digest, header })
}

fn debug_records(data: &[u8]) -> Result<(Digest, &[u8])> {
    ensure!(data.starts_with(b"TQE\x1a"), "invalid IFC file signature");
    let digest: Digest = data.get(4..36).context("truncated IFC digest")?.try_into().unwrap();
    ensure!(data.get(36..38) == Some(&[0, 44]), "unsupported IFC version (expected 0.44)");
    ensure!(data.get(39) == Some(&2), "unsupported IFC machine (expected x64)");
    let section = |start: u32, size: u32| {
        let start = start as usize;
        let end = start.checked_add(size as usize).context("IFC section size overflow")?;
        data.get(start..end).context("IFC section extends past the file")
    };
    let strings = section(u32_at(data, 44)?, u32_at(data, 48)?)?;
    let count = u32_at(data, 68)?.checked_mul(16).context("IFC partition count overflow")?;
    for row in section(u32_at(data, 64)?, count)?.as_chunks::<16>().0 {
        let start = u32_at(row, 0)? as usize;
        let name = strings.get(start..).context("invalid IFC partition name offset")?;
        let end = name.iter().position(|&byte| byte == 0).context("unterminated IFC partition name")?;
        if &name[..end] == b".msvc.trait.debug-records" {
            ensure!(u32_at(row, 12)? == 1, "invalid IFC debug record element size");
            return Ok((digest, section(u32_at(row, 4)?, u32_at(row, 8)?)?));
        }
    }
    bail!("IFC has no .msvc.trait.debug-records partition")
}

fn key(path: &str) -> String {
    path.replace('\\', "/").to_ascii_lowercase()
}

fn basename(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// Read the string forms MSVC emits in IFC maps, including escaped path separators.
fn quoted(input: &str) -> Result<(String, &str)> {
    let input = input.trim_start();
    let quote = input.chars().next().context("missing IFC map string")?;
    ensure!(matches!(quote, '\'' | '"'), "expected a quoted IFC map string");
    let mut chars = input[1..].char_indices();
    let mut value = String::new();
    while let Some((offset, c)) = chars.next() {
        if c == quote {
            return Ok((value, &input[offset + 2..]));
        }
        if quote == '"' && c == '\\' {
            let escape = chars.next().context("unfinished IFC map escape")?.1;
            value.push(match escape {
                '"' | '\\' => escape,
                'b' => '\u{8}',
                'f' => '\u{c}',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'u' | 'U' => {
                    let mut code = 0;
                    for _ in 0..if escape == 'u' { 4 } else { 8 } {
                        let digit = chars.next().and_then(|(_, c)| c.to_digit(16)).context("invalid IFC map escape")?;
                        code = code * 16 + digit;
                    }
                    char::from_u32(code).context("invalid IFC map Unicode escape")?
                }
                _ => bail!("invalid IFC map escape \\{escape}"),
            });
        } else {
            value.push(c);
        }
    }
    bail!("unterminated IFC map string")
}

#[derive(Default)]
struct Names {
    full: FxHashMap<String, Vec<PathBuf>>,
    base: FxHashMap<String, Vec<PathBuf>>,
}

impl Names {
    fn insert(&mut self, name: &str, path: PathBuf) {
        let name = key(name);
        self.base.entry(basename(&name).to_owned()).or_default().push(path.clone());
        self.full.entry(name).or_default().push(path);
    }

    fn candidates(&self, name: &str) -> Option<&[PathBuf]> {
        let name = key(name);
        self.full.get(&name).or_else(|| self.base.get(basename(&name))).map(Vec::as_slice)
    }

    fn read(&mut self, map: &Path, data: &[u8]) -> Result<()> {
        let text = std::str::from_utf8(data).context("IFC map is not UTF-8")?.trim_start_matches('\u{feff}');
        let mut header_unit = false;
        let mut name = None;
        let mut path = None;
        for line in text.lines().chain(["[]"]) {
            let line = line.trim();
            if line.starts_with('[') {
                if header_unit {
                    let name: String = name.take().context("IFC map header unit has no name")?;
                    let relative = path.take().context("IFC map header unit has no ifc path")?;
                    let file = map.parent().unwrap_or_else(|| Path::new("")).join(relative);
                    self.insert(&name, file);
                }
                header_unit = line.split('#').next().unwrap_or("").trim_end() == "[[header-unit]]";
            } else if header_unit && let Some((field, value)) = line.split_once('=') {
                let value = value.trim_start();
                match field.trim() {
                    "name" => {
                        let value = value.strip_prefix('[').context("expected IFC header-unit name tuple")?;
                        let (mode, rest) = quoted(value)?;
                        ensure!(matches!(mode.as_str(), "quote" | "angle"), "invalid IFC header-unit mode");
                        let (header, rest) =
                            quoted(rest.trim_start().strip_prefix(',').context("missing IFC header name")?)?;
                        ensure!(rest.trim_start().starts_with(']'), "unterminated IFC header-unit name tuple");
                        ensure!(name.replace(header).is_none(), "duplicate IFC header-unit name");
                    }
                    "ifc" => ensure!(path.replace(PathBuf::from(quoted(value)?.0)).is_none(), "duplicate IFC path"),
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

impl Inputs {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn digests(&self) -> Vec<Digest> {
        let mut digests: Vec<_> = self.0.keys().copied().collect();
        digests.sort_unstable();
        digests
    }

    /// Resolve and record only the files named by actual object type records.
    pub fn load<'a>(
        map_paths: &[PathBuf],
        streams: impl Iterator<Item = Result<&'a [u8]>>,
        mut read: impl FnMut(&Path) -> Result<&'a [u8]>,
    ) -> Result<Self> {
        let mut names = Names::default();
        for path in map_paths {
            names.read(path, read(path)?).with_context(|| format!("{}: reading IFC map", path.display()))?;
        }
        let mut inputs = Self::default();
        let mut files = FxHashMap::default();
        for stream in streams {
            if let Some(bytes) = stream?.get(4..) {
                for record in record_iter(bytes) {
                    let record = record?;
                    if !is_placeholder(record) {
                        continue;
                    }
                    let needed = placeholder(record)?;
                    if inputs.0.contains_key(&needed.digest) {
                        continue;
                    }
                    let candidates = names
                        .candidates(needed.header)
                        .with_context(|| format!("no IFC mapping for header unit `{}`", needed.header))?;
                    let mut matched = false;
                    for path in candidates {
                        let (digest, bytes) = *match files.entry(path) {
                            Entry::Occupied(entry) => entry.into_mut(),
                            Entry::Vacant(entry) => entry.insert(
                                debug_records(read(path)?)
                                    .with_context(|| format!("{}: reading IFC debug records", path.display()))?,
                            ),
                        };
                        if digest != needed.digest {
                            continue;
                        }
                        inputs.0.insert(digest, Blob { path: path.clone(), bytes: bytes.into() });
                        matched = true;
                        break;
                    }
                    ensure!(matched, "IFC digest mismatch for header unit `{}`", needed.header);
                }
            }
        }
        Ok(inputs)
    }
}

/// Cache the merged type map once per IFC, even when many objects refer to it.
pub struct Resolutions<'a> {
    inputs: &'a Inputs,
    merged: FxHashMap<Digest, Vec<Index>>,
}

impl<'a> Resolutions<'a> {
    pub fn new(inputs: &'a Inputs) -> Self {
        Self { inputs, merged: FxHashMap::default() }
    }

    pub fn resolve(&mut self, record: &[u8], types: &mut Table, ids: &mut Table) -> Result<Index> {
        let needed = placeholder(record)?;
        let indices = match self.merged.entry(needed.digest) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let blob = self
                    .inputs
                    .0
                    .get(&needed.digest)
                    .with_context(|| format!("no IFC debug records for header unit `{}`", needed.header))?;
                let mut refs = Vec::new();
                let records: Vec<_> =
                    record_iter(&blob.bytes).map(|bytes| parse_record(bytes?, &mut refs)).collect::<Result<_>>()?;
                entry.insert(
                    merge_records(&records, &refs, None, types, ids)
                        .with_context(|| format!("{}: merging IFC debug records", blob.path.display()))?,
                )
            }
        };
        let index = indices
            .get(needed.index)
            .copied()
            .with_context(|| format!("IFC debug type index is out of range for `{}`", needed.header))?;
        ensure!(index.space == bald_codeview_types::Space::Type, "IFC record names a CodeView item ID");
        Ok(index)
    }
}
