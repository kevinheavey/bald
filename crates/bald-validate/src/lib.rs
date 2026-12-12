//! Independent checks for cold, static x86-64 executables and ordered direct objects.
//! See the package README for the exact input contract.
#![forbid(unsafe_code)]

mod binding;
mod fields;
mod mapping;

use bald_validate_elf::{Elf, ReadError, Section, parse};
use binding::Bindings;
use std::collections::BTreeMap;
use std::fmt;

/// These facts come from the invocation, never from the image.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub stripped: bool,
    pub text: Option<u64>,
    pub data: Option<u64>,
}

/// Nonempty input contributions, checked relocation fields and contributed bytes
/// (including zero fill, excluding padding). Returned only after complete coverage.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub sections: usize,
    pub fields: usize,
    pub bytes: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl Error {
    fn context(self, context: &str) -> Self {
        match self {
            Self::Unsupported(s) => Self::Unsupported(format!("{context}: {s}")),
            Self::Contradiction(s) => Self::Contradiction(format!("{context}: {s}")),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::Contradiction(s) => write!(f, "contradiction: {s}"),
        }
    }
}

impl std::error::Error for Error {}

fn ordinary(section: &Section<'_>) -> bool {
    matches!(
        (section.name, section.kind, section.flags),
        (b".text", 1, 6) | (b".rodata", 1, 2) | (b".data", 1, 3) | (b".bss", 8, 3)
    )
}

#[derive(Default)]
struct Layout<'a> {
    expected: Coverage,
    sizes: BTreeMap<&'a [u8], u64>,
    offsets: BTreeMap<(usize, usize), u64>,
}

impl<'a> Layout<'a> {
    fn add(&mut self, file: usize, obj: &Elf<'a>) -> Result<(), Error> {
        if obj.kind != 1 || obj.sections.is_empty() || !obj.segments.is_empty() {
            return Err(Error::Unsupported("expected a direct ET_REL input".into()));
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.kind == 4 {
                // Count advertised records independently from decoded rows.
                self.expected.fields += s.data.len() / 24;
            }
            if s.flags & 2 == 0 {
                if matches!(s.kind, 0 | 2 | 3 | 4) || matches!(s.name, b".note.GNU-stack" | b".comment") && s.kind == 1
                {
                    continue;
                }
                return Err(Error::Unsupported(format!("metadata section {idx}")));
            }
            let align = s.align.max(1);
            if !ordinary(s) || !align.is_power_of_two() {
                return Err(Error::Unsupported(format!("input section {idx} {:?}", String::from_utf8_lossy(s.name))));
            }
            let end = self.sizes.entry(s.name).or_default();
            let start =
                end.checked_next_multiple_of(align).ok_or_else(|| Error::Unsupported("alignment overflow".into()))?;
            *end = start.checked_add(s.size).ok_or_else(|| Error::Unsupported("section extent overflow".into()))?;
            if s.size != 0 {
                self.expected.sections += 1;
                self.expected.bytes = self
                    .expected
                    .bytes
                    .checked_add(s.size)
                    .ok_or_else(|| Error::Unsupported("input byte count overflow".into()))?;
            }
            self.offsets.insert((file, idx), start);
        }
        Ok(())
    }

    fn locate(&self, image: &Elf<'_>) -> Result<BTreeMap<&'a [u8], usize>, Error> {
        let mut sections = BTreeMap::new();
        for (idx, s) in image.sections.iter().enumerate() {
            if s.flags & 2 == 0 {
                continue;
            }
            if !ordinary(s) {
                return Err(Error::Contradiction(format!("unexpected allocated output section {idx}")));
            }
            let Some((&name, &size)) = self.sizes.get_key_value(s.name) else {
                if s.size == 0 {
                    continue;
                }
                return Err(Error::Contradiction(format!("unexplained output section {idx}")));
            };
            if s.size != size || sections.insert(name, idx).is_some() {
                return Err(Error::Contradiction(format!(
                    "duplicate or wrong extent for {:?}",
                    String::from_utf8_lossy(name)
                )));
            }
        }
        for (&name, &size) in &self.sizes {
            if size != 0 && !sections.contains_key(name) {
                return Err(Error::Contradiction(format!("missing output {:?}", String::from_utf8_lossy(name))));
            }
        }
        Ok(sections)
    }
}

#[derive(Clone, Copy)]
struct Location {
    output: usize,
    address: u64,
}

type Locations = BTreeMap<(usize, usize), Location>;

/// Verify an image for the specified invocation. The input order includes repeated files.
pub fn validate(options: &Options, inputs: &[&[u8]], image: &[u8]) -> Result<Coverage, Error> {
    let mut objects = Vec::new();
    let mut layout = Layout::default();
    let mut bindings = Bindings::default();
    for (file, bytes) in inputs.iter().enumerate() {
        let obj = parse(bytes).map_err(|s| Error::Unsupported(format!("input {file}: {s}")))?;
        layout.add(file, &obj).map_err(|e| e.context(&format!("input {file}")))?;
        bindings.add(file, &obj).map_err(|e| e.context(&format!("input {file}")))?;
        objects.push(obj);
    }
    bindings.complete()?;
    let out = parse(image).map_err(|error| match error {
        ReadError::Unsupported(reason) => Error::Unsupported(reason),
        ReadError::Malformed(reason) => Error::Contradiction(reason),
    })?;
    if !out.relas.is_empty() {
        return Err(Error::Unsupported("retained output relocation records".into()));
    }
    mapping::check(&out, options)?;
    let sections = layout.locate(&out)?;
    let mut locations = Locations::new();
    for (&(file, idx), &offset) in &layout.offsets {
        let s = objects[file].sections[idx];
        if let Some(&output) = sections.get(s.name) {
            let address = out.sections[output]
                .addr
                .checked_add(offset)
                .ok_or_else(|| Error::Contradiction("address overflow".into()))?;
            if !address.is_multiple_of(s.align.max(1)) {
                return Err(Error::Contradiction(format!("input {file}, section {idx}: misaligned")));
            }
            locations.insert((file, idx), Location { output, address });
        }
    }
    bindings.check_symbols(&objects, &locations, &out, options.stripped)?;
    let mut coverage = Coverage::default();
    for (file, obj) in objects.iter().enumerate() {
        let mut tables = BTreeMap::<usize, Vec<_>>::new();
        for rela in &obj.relas {
            tables.entry(rela.section).or_default().push(*rela);
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.flags & 2 == 0 || s.size == 0 {
                continue;
            }
            let loc = locations.get(&(file, idx)).ok_or_else(|| Error::Contradiction("missing placement".into()))?;
            if s.kind != 8 {
                let dest = out.sections[loc.output];
                let at = (loc.address - dest.addr) as usize;
                let actual = dest
                    .data
                    .get(at..)
                    .and_then(|tail| tail.get(..s.data.len()))
                    .ok_or_else(|| Error::Contradiction("truncated output contribution".into()))?;
                let mut relas = tables.remove(&idx).unwrap_or_default();
                relas.sort_by_key(|r| r.offset);
                coverage.fields += fields::check(s.data, actual, loc.address, &relas, |symbol| {
                    bindings.address(&objects, &locations, file, symbol)
                })
                .map_err(|e| e.context(&format!("input {file}, section {idx}")))?;
            }
            coverage.sections += 1;
            coverage.bytes =
                coverage.bytes.checked_add(s.size).ok_or_else(|| Error::Contradiction("size overflow".into()))?;
        }
        if !tables.is_empty() {
            return Err(Error::Unsupported(format!("input {file}: relocation outside initialized contributions")));
        }
    }
    if layout.expected != coverage {
        return Err(Error::Contradiction(format!(
            "incomplete scan, expected {:?}, checked {coverage:?}",
            layout.expected
        )));
    }
    Ok(coverage)
}
