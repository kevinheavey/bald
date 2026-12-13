//! Independent verification of ordered ELF64 x86-64 partial links (`ld -r`).
//!
//! A partial link leaves RELA records for a later consumer. Check the
//! unmodified section contents *and* those records, including which symbol
//! each row references. Numeric section and symbol indices are file-local.
//! No archives, scripts, section groups, merging, stripping or garbage
//! collection. A later executable needs its own final-link validation.
//! FILE rows and nonallocated compiler comments carry no placement
//! obligations. References into this metadata are outside the profile.
#![forbid(unsafe_code)]

mod records;
mod sections;

use bald_validate_elf::{Elf, ReadError, parse};
use bald_validate_placement::Location;
use records::{Origin, Records, Site};
use std::collections::BTreeMap;
type Locations = BTreeMap<(usize, usize), Location>;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    /// Nonempty allocated input contributions, including NOBITS.
    pub sections: usize,
    /// Retained RELA records.
    pub fields: usize,
    /// Named local rows and distinct nonlocal names, including unresolved ones.
    pub symbols: usize,
    /// Contributed memory bytes, excluding output padding.
    pub bytes: u64,
}

#[derive(Clone, Copy)]
struct Place {
    section: usize,
    offset: u64,
}

fn object(bytes: &[u8], file: Option<usize>) -> Result<Elf<'_>, Error> {
    let bad = |reason| match file {
        Some(i) => Error::Unsupported(format!("input {i}: {reason}")),
        None => Error::Contradiction(format!("relocatable output: {reason}")),
    };
    let elf = parse(bytes).map_err(|e| match e {
        ReadError::Malformed(reason) => bad(reason),
        ReadError::Unsupported(reason) => Error::Unsupported(reason),
    })?;
    sections::profile(&elf).map_err(bad)?;
    Ok(elf)
}

/// The order includes every occurrence of each regular input object.
pub fn validate(inputs: &[&[u8]], image: &[u8]) -> Result<Coverage, Error> {
    let objects = inputs.iter().enumerate().map(|(i, b)| object(b, Some(i))).collect::<Result<Vec<_>, _>>()?;
    let out = object(image, None)?;
    // Both sides may omit a stack declaration. Preserve an explicit
    // nonexecutable requirement and decline mixed legacy policy.
    let stack = |e: &Elf<'_>| e.sections.iter().any(|s| s.name == b".note.GNU-stack");
    if objects.iter().any(stack) {
        if !objects.iter().all(stack) {
            return Err(Error::Unsupported("mixed stack declarations".into()));
        }
        if !stack(&out) {
            return Err(Error::Contradiction("missing nonexecutable stack declaration".into()));
        }
    }
    let mut coverage = Coverage::default();
    let mut layout = sections::Layout::new(&out)?;
    let mut expected = Records::default();
    for (i, obj) in objects.iter().enumerate() {
        let places = layout.place(obj, &out, &mut coverage)?;
        expected.add(obj, &places, Origin::Input).map_err(|s| Error::Unsupported(format!("input {i}: {s}")))?;
    }
    let identity = layout.finish(&out)?;
    if coverage.sections == 0 {
        return Err(Error::Unsupported("no nonempty allocated contributions".into()));
    }
    let mut observed = Records::default();
    observed.add(&out, &identity, Origin::Output).map_err(Error::Contradiction)?;
    expected.compare(observed, &mut coverage)?;
    Ok(coverage)
}

/// Check retained RELAs in an unstripped ET_EXEC (`--emit-relocs`). The
/// caller independently checks final placements, bindings and relocated
/// bytes. This profile requires every allocated input contribution, with
/// no garbage collection or merge sections. Includes retained PC fields
/// in independently checked unwind records.
pub fn retained(objects: &[Elf<'_>], image: &Elf<'_>, locations: &Locations) -> Result<usize, Error> {
    if image.kind != 2 {
        return Err(Error::Unsupported("retained records require ET_EXEC".into()));
    }
    sections::final_tables(image)?;
    let mut sites = bald_validate_frames::initial_pc_sites(image).map_err(|e| match e {
        bald_validate_frames::Error::Unsupported(s) => Error::Unsupported(s),
        bald_validate_frames::Error::Contradiction(s) => Error::Contradiction(s),
    })?;
    let mut expected = Records::default();
    for (file, obj) in objects.iter().enumerate() {
        sections::profile(obj).map_err(Error::Unsupported)?;
        let mut places = vec![None; obj.sections.len()];
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
            if s.name == b".eh_frame" {
                continue;
            }
            let Some(loc) = locations.get(&(file, idx)) else {
                if s.size == 0 {
                    continue;
                }
                return Err(Error::Unsupported(format!("no retained placement for input {file}, section {idx}")));
            };
            let dest = image
                .sections
                .get(loc.output)
                .ok_or_else(|| Error::Contradiction("invalid retained section".into()))?;
            let offset = loc
                .address
                .checked_sub(dest.addr)
                .filter(|&v| v <= dest.size && s.size <= dest.size - v)
                .ok_or_else(|| Error::Contradiction("invalid retained contribution range".into()))?;
            places[idx] = Some(Place { section: loc.output, offset });
        }
        let frames = frame_sites(obj, file, locations, &mut sites)?;
        expected
            .add(obj, &places, Origin::FinalInput(&frames))
            .map_err(|s| Error::Unsupported(format!("input {file}: {s}")))?;
    }
    if !sites.is_empty() {
        return Err(Error::Contradiction("extra retained frame sites".into()));
    }
    let identity: Vec<_> = image
        .sections
        .iter()
        .enumerate()
        .map(|(section, s)| (s.flags & 2 != 0).then_some(Place { section, offset: 0 }))
        .collect();
    let mut observed = Records::default();
    observed.add(image, &identity, Origin::Output).map_err(Error::Contradiction)?;
    expected.compare_fields(observed)
}

// A final link can share common records, so the input .eh_frame no
// longer has a single displacement. Match each FDE by its independently
// established initial PC before checking the corresponding RELA.
fn frame_sites(
    obj: &Elf<'_>,
    file: usize,
    locations: &Locations,
    sites: &mut BTreeMap<u64, Site>,
) -> Result<BTreeMap<Site, Site>, Error> {
    let mut result = BTreeMap::new();
    for r in obj.relas.iter().filter(|r| obj.sections.get(r.section).is_some_and(|s| s.name == b".eh_frame")) {
        let sym = obj.symbols.get(r.symbol).ok_or_else(|| Error::Unsupported("unknown frame symbol".into()))?;
        if (sym.bind, sym.kind, r.kind) != (0, 3, 2) || r.addend < 0 {
            return Err(Error::Unsupported("expected local PC32 frame reference".into()));
        }
        let pc = locations
            .get(&(file, sym.section))
            .and_then(|p| p.address.checked_add_signed(r.addend))
            .ok_or_else(|| Error::Unsupported("unplaced frame target".into()))?;
        let site =
            sites.remove(&pc).ok_or_else(|| Error::Contradiction(format!("missing retained frame for {pc:#x}")))?;
        result.insert((r.section, r.offset), site);
    }
    Ok(result)
}
