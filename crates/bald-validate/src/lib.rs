//! Independent checks for static x86-64 executables and ordered objects and regular GNU archives.
//! See the package README for the exact input contract.
#![forbid(unsafe_code)]

mod binding;
mod fields;
mod gc;
mod replaced;

use bald_validate_elf::{Elf, ReadError, Section, mapping, parse};
use binding::Bindings;
use std::collections::BTreeMap;
use std::fmt;

/// These facts come from the invocation, never from the image.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub stripped: bool,
    /// Collect unreachable input sections from the entry and explicit retain roots.
    pub gc_sections: bool,
    /// The link uses the ordinary x86-64 incremental text reservation policy.
    pub reserved: bool,
    /// Unstripped per-function incremental code with a frame search table.
    pub replaced: bool,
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
    /// Live unwind descriptions, checked separately from ordinary contributions.
    pub frames: usize,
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

// A suffix changes the input identity, never its output permissions.
// Reject special ordering and RELRO classes before computing placement.
fn family(name: &[u8]) -> Option<&'static [u8]> {
    for base in [b".text".as_slice(), b".rodata", b".data", b".bss"] {
        if name == base {
            return Some(base);
        }
        if let Some(suffix) = name.strip_prefix(base).and_then(|n| n.strip_prefix(b".")) {
            let first = suffix.split(|&b| b == b'.').next()?;
            if first.is_empty()
                || base == b".text"
                    && matches!(first, b"hot" | b"unlikely" | b"startup" | b"exit" | b"sorted" | b"cold")
                || base == b".data" && matches!(first, b"rel" | b"relro")
            {
                return None;
            }
            return Some(base);
        }
    }
    None
}

fn ordinary(section: &Section<'_>, gc: bool, name: &[u8]) -> bool {
    let flags = if gc { section.flags & !gc::RETAIN } else { section.flags };
    matches!((name, section.kind, flags), (b".text", 1, 6) | (b".rodata", 1, 2) | (b".data", 1, 3) | (b".bss", 8, 3))
}

// Enumerate the admissible slot sizes using wide integers. Require the
// smallest power of two or intervening half step that covers all headroom.
fn reserved_size(size: u64) -> Result<u64, Error> {
    if size == 0 {
        return Ok(0);
    }
    let need = u128::from(size) * 3 / 2 + 48;
    (5..64)
        .flat_map(|power| [1u64 << power, 3u64 << (power - 1)])
        .find(|&capacity| u128::from(capacity) >= need)
        .ok_or_else(|| Error::Unsupported("unrepresentable text reservation".into()))
}

#[derive(Default)]
struct Layout {
    expected: Coverage,
    sizes: BTreeMap<&'static [u8], u64>,
    offsets: BTreeMap<(usize, usize), u64>,
}

impl Layout {
    fn add(&mut self, file: usize, obj: &Elf<'_>, options: &Options, dead: &gc::Discarded) -> Result<(), Error> {
        if obj.kind != 1 || obj.sections.is_empty() || !obj.segments.is_empty() {
            return Err(Error::Unsupported("expected a direct ET_REL input".into()));
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.kind == 4 && obj.sections[s.info].name != b".eh_frame" && !dead.contains(&(file, s.info)) {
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
            if s.name == b".eh_frame" {
                continue; // Frame PC references describe code but never keep it alive.
            }
            let align = s.align.max(1);
            let name = family(s.name).unwrap_or_default();
            if !ordinary(s, options.gc_sections, name) || !align.is_power_of_two() {
                return Err(Error::Unsupported(format!("input section {idx} {:?}", String::from_utf8_lossy(s.name))));
            }
            if dead.contains(&(file, idx)) {
                continue;
            }
            let end = self.sizes.entry(name).or_default();
            let start =
                end.checked_next_multiple_of(align).ok_or_else(|| Error::Unsupported("alignment overflow".into()))?;
            let extent = if options.reserved && name == b".text" { reserved_size(s.size)? } else { s.size };
            *end = start.checked_add(extent).ok_or_else(|| Error::Unsupported("section extent overflow".into()))?;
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

    fn locate(&self, image: &Elf<'_>, gc: bool) -> Result<BTreeMap<&'static [u8], usize>, Error> {
        let mut sections = BTreeMap::new();
        for (idx, s) in image.sections.iter().enumerate() {
            if s.flags & 2 == 0 {
                continue;
            }
            if matches!(s.name, b".eh_frame" | b".eh_frame_hdr") {
                continue;
            }
            if !ordinary(s, gc, s.name) {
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
    if options.replaced && (options.reserved || options.stripped || !options.gc_sections) {
        return Err(Error::Unsupported("re-placement needs unstripped GC and no fixed slots".into()));
    }
    let selected;
    let inputs = if inputs.iter().any(|b| b.starts_with(b"!<arch>\n")) {
        selected = bald_validate_archive::select(inputs).map_err(|error| match error {
            bald_validate_archive::Error::Unsupported(s) => Error::Unsupported(s),
            bald_validate_archive::Error::Contradiction(s) => Error::Contradiction(s),
        })?;
        &selected[..]
    } else {
        inputs
    };
    let mut objects = Vec::new();
    let mut layout = Layout::default();
    let mut bindings = Bindings::default();
    for (file, bytes) in inputs.iter().enumerate() {
        let obj = parse(bytes).map_err(|s| Error::Unsupported(format!("input {file}: {s}")))?;
        bindings.add(file, &obj).map_err(|e| e.context(&format!("input {file}")))?;
        objects.push(obj);
    }
    bindings.complete(options.gc_sections)?;
    let dead = if options.gc_sections { gc::discarded(&objects, &bindings)? } else { gc::Discarded::new() };
    for (file, obj) in objects.iter().enumerate() {
        layout.add(file, obj, options, &dead).map_err(|e| e.context(&format!("input {file}")))?;
    }
    let output_error = |error| match error {
        ReadError::Unsupported(reason) => Error::Unsupported(reason),
        ReadError::Malformed(reason) => Error::Contradiction(reason),
    };
    let out = parse(image).map_err(output_error)?;
    if !out.relas.is_empty() {
        return Err(Error::Unsupported("retained output relocation records".into()));
    }
    mapping::check(&out, options.text, options.data, options.replaced.then_some(image)).map_err(output_error)?;
    let locations = if options.replaced {
        replaced::locate(&objects, &out, &layout)?
    } else {
        let sections = layout.locate(&out, options.gc_sections)?;
        let mut locations = Locations::new();
        for (&(file, idx), &offset) in &layout.offsets {
            let s = objects[file].sections[idx];
            if let Some(&output) = sections.get(family(s.name).unwrap_or_default()) {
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
        locations
    };
    bindings.check_symbols(&objects, &locations, &out, options.stripped, &dead)?;
    let mut coverage = Coverage::default();
    for (file, obj) in objects.iter().enumerate() {
        let mut tables = BTreeMap::<usize, Vec<_>>::new();
        for rela in &obj.relas {
            if obj.sections[rela.section].name != b".eh_frame" && !dead.contains(&(file, rela.section)) {
                tables.entry(rela.section).or_default().push(*rela);
            }
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.flags & 2 == 0 || s.size == 0 || s.name == b".eh_frame" || dead.contains(&(file, idx)) {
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
    coverage.frames = bald_validate_frames::check(
        &objects,
        &out,
        |file, section| locations.get(&(file, section)).map(|loc| loc.address),
        options.replaced,
    )
    .map_err(|error| match error {
        bald_validate_frames::Error::Unsupported(s) => Error::Unsupported(s),
        bald_validate_frames::Error::Contradiction(s) => Error::Contradiction(s),
    })?;
    Ok(coverage)
}

#[cfg(test)]
mod tests {
    use super::reserved_size;

    #[test]
    fn reservations_use_the_smallest_fitting_slot() {
        for (bytes, capacity) in [(0, 0), (1, 64), (11, 64), (12, 96), (32, 96), (33, 128), (54, 192)] {
            assert_eq!(reserved_size(bytes), Ok(capacity));
        }
        assert_eq!(reserved_size((1 << 63) - 32), Ok(3 << 62));
        assert!(reserved_size((1 << 63) - 31).is_err());
        assert!(reserved_size(u64::MAX).is_err());
    }
}
