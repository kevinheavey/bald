//! Independent selection of regular and thin GNU archive members.
//! This stage sees only ordered input snapshots, before section collection.
#![forbid(unsafe_code)]

use bald_validate_elf::parse;
use object::archive::{Header, MAGIC, THIN_MAGIC};
use object::read::archive::{ArchiveFile, ArchiveKind};
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

mod policy;

#[derive(Debug)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl From<object::Error> for Error {
    fn from(error: object::Error) -> Self {
        Self::Unsupported(error.to_string())
    }
}

/// Paths of external members, in physical order, for the invocation
/// snapshotter. A regular archive or direct object has no such dependencies.
/// GNU encodes references into nested archives with an additional ":offset";
/// those do not name a standalone file and are outside this profile.
pub fn thin_members(bytes: &[u8]) -> Result<Vec<&[u8]>, Error> {
    if !bytes.starts_with(&THIN_MAGIC) || bytes == THIN_MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes)?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err(Error::Unsupported("expected a GNU thin archive".into()));
    }
    let mut paths = Vec::new();
    for member in archive.members() {
        let member = member?;
        let simple_offset = member.header().is_some_and(|h| {
            let name = h.name.trim_ascii_end();
            name.len() > 1 && name[0] == b'/' && name[1..].iter().all(u8::is_ascii_digit)
        });
        if !member.is_thin() || !simple_offset || member.name().is_empty() || member.name().contains(&0) {
            return Err(Error::Unsupported("malformed or nested thin member".into()));
        }
        paths.push(member.name());
    }
    Ok(paths)
}

type Name<'a> = &'a [u8];

struct Object<'a> {
    bytes: &'a [u8],
    definitions: Vec<(Name<'a>, bool)>,
    demands: Vec<Name<'a>>,
}

impl<'a> Object<'a> {
    fn read(bytes: &'a [u8]) -> Result<Self, Error> {
        let elf = parse(bytes).map_err(|error| Error::Unsupported(error.to_string()))?;
        if elf.kind != 1 || elf.sections.is_empty() || !elf.segments.is_empty() {
            return Err(Error::Unsupported("expected an ELF relocatable object".into()));
        }
        let mut obj = Self { bytes, definitions: Vec::new(), demands: Vec::new() };
        // Regular static archive lookup uses the indexed name even for
        // hidden definitions. The binding checker restricts visibility on
        // the extracted objects. An unused member's visibility is immaterial.
        for s in elf.symbols.into_iter().filter(|s| s.bind != 0) {
            if s.bind > 2
                || !matches!(s.kind, 0..=2 | 6)
                || s.name.is_empty()
                || s.name.contains(&b'@')
                || s.section >= elf.sections.len()
            {
                return Err(Error::Unsupported(format!("archive binding {:?}", String::from_utf8_lossy(s.name))));
            }
            if s.section != 0 {
                obj.definitions.push((s.name, s.bind == 1));
            } else if s.bind == 1 {
                // Weak references alone never pull a member. Strong uses in
                // sections that GC may later discard still participate here.
                obj.demands.push(s.name);
            }
        }
        Ok(obj)
    }
}

// Only accept archives whose index names every definition in member order.
// This permits a direct scan of ordinary members without trusting an index
// to omit a provider, redirect a name or reorder competing definitions.
fn members<'a>(input: &Input<'a>) -> Result<Vec<Object<'a>>, Error> {
    let bytes = input.bytes;
    let thin = thin_members(bytes)?;
    if thin.len() != input.thin.len() {
        return Err(Error::Unsupported("wrong number of thin member snapshots".into()));
    }
    if bytes == MAGIC || bytes == THIN_MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes)?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err(Error::Unsupported("expected an indexed GNU archive".into()));
    }
    let mut index = archive.symbols()?.ok_or_else(|| Error::Unsupported("missing archive index".into()))?;
    let mut objects = Vec::new();
    for (i, member) in archive.members().enumerate() {
        let member = member?;
        // The GNU index points to a member header, not the start of ELF data.
        if member.header().is_none_or(|h| h.name.starts_with(b"#1/")) {
            return Err(Error::Unsupported("non-GNU member header".into()));
        }
        let (offset, data) = if member.is_thin() {
            // External members have no in-archive payload or padding.
            // Their headers occupy the final contiguous run of the file.
            let distance = (thin.len() - i).checked_mul(size_of::<Header>());
            let at = distance
                .and_then(|n| bytes.len().checked_sub(n))
                .ok_or_else(|| Error::Unsupported("invalid thin member offset".into()))?;
            let data = input.thin[i].as_ref();
            if member.size() != data.len() as u64 {
                return Err(Error::Unsupported(format!("thin member {i} size mismatch")));
            }
            (at as u64, data)
        } else {
            let at = member
                .file_range()
                .0
                .checked_sub(size_of::<Header>() as u64)
                .ok_or_else(|| Error::Unsupported("invalid archive member offset".into()))?;
            (at, member.data(bytes)?)
        };
        let obj = Object::read(data)?;
        for &(name, _) in &obj.definitions {
            let advertised = index.next().transpose()?;
            if !advertised.is_some_and(|s| s.offset().0 == offset && s.name() == name) {
                return Err(Error::Unsupported(format!("archive index mismatch at member {offset:#x}")));
            }
        }
        objects.push(obj);
    }
    if index.next().is_some() {
        return Err(Error::Unsupported("extra archive index entry".into()));
    }
    Ok(objects)
}

/// Select the contract from the invocation, never from an image's contents.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Positional GNU lookup. Decline otherwise unresolved backward pulls.
    Gnu,
    /// Positional lookup with Bald's fallback for an isolated chain of
    /// otherwise unresolved demands. Mixed group rescans and interleaving
    /// backward pulls are outside this contract.
    BaldGnu,
    /// Bald's default lazy archive mode.
    BaldLld,
}

/// An argument occurrence, including the state in force at that position.
/// Capture thin snapshots in the order returned by [`thin_members`].
#[derive(Clone, Copy, Default)]
pub struct Input<'a> {
    pub bytes: &'a [u8],
    pub whole_archive: bool,
    pub group: Option<usize>,
    pub thin: &'a [Arc<[u8]>],
}

struct Operand {
    objects: Range<usize>,
    lazy: bool,
    group: Option<usize>,
}

fn read<'a>(input: &Input<'a>, objects: &mut Vec<Object<'a>>) -> Result<Operand, Error> {
    let start = objects.len();
    let archive = input.bytes.starts_with(&MAGIC) || input.bytes.starts_with(&THIN_MAGIC);
    if archive {
        objects.extend(members(input)?);
    } else {
        if !input.thin.is_empty() {
            return Err(Error::Unsupported("thin snapshots on a direct object".into()));
        }
        objects.push(Object::read(input.bytes)?);
    }
    Ok(Operand { objects: start..objects.len(), lazy: archive && !input.whole_archive, group: input.group })
}

/// Return the checked ordered object slices, preserving repeated occurrences.
/// A group identifier denotes one contiguous, non-nested --start-group block.
/// Undefined demands left by selection are checked for liveness after GC.
pub fn select_with<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<&'a [u8]>) -> Result<Vec<&'a [u8]>, Error> {
    let entry = entry.unwrap_or(b"_start");
    if entry.is_empty() || entry.contains(&0) {
        return Err(Error::Unsupported("invalid archive entry name".into()));
    }
    let mut groups = BTreeSet::new();
    let mut objects = Vec::new();
    let mut operands = Vec::new();
    for (i, input) in inputs.iter().enumerate() {
        if let Some(id) = input.group
            && (i == 0 || inputs[i - 1].group != Some(id))
            && !groups.insert(id)
        {
            return Err(Error::Unsupported(format!("discontiguous group {id}")));
        }
        let operand = read(input, &mut objects).map_err(|e| match e {
            Error::Unsupported(reason) => Error::Unsupported(format!("input {i}: {reason}")),
            Error::Contradiction(reason) => Error::Contradiction(format!("input {i}: {reason}")),
        })?;
        operands.push(operand);
    }
    let selected = policy::order(mode, &operands, &objects, entry)?;
    Ok(selected.into_iter().map(|i| objects[i].bytes).collect())
}

/// Original positional contract: regular GNU archives, -e _start, no groups.
pub fn select<'a>(inputs: &[&'a [u8]]) -> Result<Vec<&'a [u8]>, Error> {
    if inputs.iter().any(|bytes| bytes.starts_with(&THIN_MAGIC)) {
        return Err(Error::Unsupported("thin archive without invocation".into()));
    }
    let files: Vec<_> = inputs.iter().map(|&bytes| Input { bytes, ..Input::default() }).collect();
    select_with(Mode::Gnu, &files, None)
}
