//! Independent positional extraction for regular GNU archives.
//! This stage sees only ordered input snapshots, before section collection.
#![forbid(unsafe_code)]

use bald_validate_elf::parse;
use object::archive::{Header, MAGIC, THIN_MAGIC};
use object::read::archive::{ArchiveFile, ArchiveKind};
use std::collections::{BTreeMap, BTreeSet};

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
                || s.kind > 2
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
fn members(bytes: &[u8]) -> Result<Vec<Object<'_>>, Error> {
    if bytes == MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes)?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err(Error::Unsupported("expected an indexed GNU archive".into()));
    }
    let mut index = archive.symbols()?.ok_or_else(|| Error::Unsupported("missing archive index".into()))?;
    let mut objects = Vec::new();
    for member in archive.members() {
        let member = member?;
        // The GNU index points to a member header, not the start of ELF data.
        if member.header().is_none_or(|h| h.name.starts_with(b"#1/")) {
            return Err(Error::Unsupported("non-GNU member header".into()));
        }
        let offset = member
            .file_range()
            .0
            .checked_sub(size_of::<Header>() as u64)
            .ok_or_else(|| Error::Unsupported("invalid archive member offset".into()))?;
        let obj = Object::read(member.data(bytes)?)?;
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

#[derive(Default)]
struct Selection<'a> {
    selected: Vec<&'a [u8]>,
    defined: BTreeMap<Name<'a>, bool>,
    needed: BTreeSet<Name<'a>>,
    skipped: BTreeSet<Name<'a>>,
}

impl<'a> Selection<'a> {
    fn take(&mut self, obj: Object<'a>) -> Result<(), Error> {
        for (name, strong) in obj.definitions {
            let already_strong = self.defined.entry(name).or_default();
            if *already_strong && strong {
                return Err(Error::Contradiction(format!(
                    "duplicate strong definition {:?}",
                    String::from_utf8_lossy(name)
                )));
            }
            *already_strong |= strong;
            self.needed.remove(name);
        }
        self.needed.extend(obj.demands.into_iter().filter(|name| !self.defined.contains_key(name)));
        self.selected.push(obj.bytes);
        Ok(())
    }

    fn archive(&mut self, mut remaining: Vec<Object<'a>>) -> Result<(), Error> {
        // Continue the scan after each pull. A demand for an earlier member
        // waits until the next pass. Every nonfinal pass removes a member.
        loop {
            let before = remaining.len();
            let mut deferred = Vec::new();
            for obj in remaining {
                if obj.definitions.iter().any(|(name, _)| self.needed.contains(name)) {
                    self.take(obj)?;
                } else {
                    deferred.push(obj);
                }
            }
            if deferred.len() == before {
                for obj in deferred {
                    self.skipped.extend(obj.definitions.into_iter().map(|(name, _)| name));
                }
                return Ok(());
            }
            remaining = deferred;
        }
    }
}

/// Return the direct objects and extracted member slices in GNU load order.
/// Caller supplies the exact command operands for a static link with -e _start.
/// The ordinary binding and GC checks decide which remaining demands are live.
pub fn select<'a>(inputs: &[&'a [u8]]) -> Result<Vec<&'a [u8]>, Error> {
    let mut state = Selection::default();
    state.needed.insert(b"_start");
    for (pos, &bytes) in inputs.iter().enumerate() {
        let result = if bytes.starts_with(&MAGIC) {
            members(bytes).and_then(|objects| state.archive(objects))
        } else if bytes.starts_with(&THIN_MAGIC) {
            Err(Error::Unsupported("thin archive".into()))
        } else {
            Object::read(bytes).and_then(|obj| state.take(obj))
        };
        result.map_err(|e| match e {
            Error::Unsupported(reason) => Error::Unsupported(format!("input {pos}: {reason}")),
            Error::Contradiction(reason) => Error::Contradiction(format!("input {pos}: {reason}")),
        })?;
    }
    // Bald's GNU driver has an extension for otherwise unresolved names.
    // Demand satisfied by a later operand or a repeated archive is ordinary.
    if let Some(name) = state.needed.intersection(&state.skipped).next() {
        return Err(Error::Unsupported(format!("backward archive demand {:?}", String::from_utf8_lossy(name))));
    }
    Ok(state.selected)
}
