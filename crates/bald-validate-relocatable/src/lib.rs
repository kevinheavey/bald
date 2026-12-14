//! Independent verification of ordered ELF64 x86-64 partial links (`ld -r`).
//!
//! A partial link leaves RELA records for a later consumer. Check the
//! unmodified section contents *and* those records, including which symbol
//! each row references. Numeric section and symbol indices are file-local.
//! Single-member code COMDATs only. No scripts, merging, stripping or garbage
//! collection. A later executable needs its own final-link validation.
//! FILE rows and nonallocated compiler comments carry no placement
//! obligations. References into this metadata are outside the profile.
#![forbid(unsafe_code)]

mod groups;
mod records;
mod sections;

use bald_validate_elf::{Elf, ReadError, parse};
use bald_validate_invocation::{Driver, Invocation};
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
    sections::profile(&elf, true).map_err(bad)?;
    Ok(elf)
}

impl From<bald_validate_archive::Error> for Error {
    fn from(error: bald_validate_archive::Error) -> Self {
        match error {
            bald_validate_archive::Error::Unsupported(why) => Self::Unsupported(why),
            bald_validate_archive::Error::Contradiction(why) => Self::Contradiction(why),
        }
    }
}

/// The order includes each input occurrence. Direct archives have
/// positional GNU semantics. Thin archives require invocation evidence.
pub fn validate(inputs: &[&[u8]], image: &[u8]) -> Result<Coverage, Error> {
    check(&bald_validate_archive::select_partial(inputs)?, image, None)
}

/// Select from frozen inputs under the actual driver's archive rules.
/// Partial links have no implicit entry demand, and may leave unresolved
/// references for the final linker.
pub fn validate_invocation(cmd: &Invocation, image: &[u8]) -> Result<Coverage, Error> {
    cmd.check_options().map_err(Error::Unsupported)?;
    if !cmd.relocatable
        || cmd.pie
        || cmd.shared
        || cmd.entry.is_some()
        || cmd.uses_dsos()
        || cmd.gcc_plugin.is_some()
        || cmd.require_native
        || !cmd.placement.is_empty()
        || !cmd.scripts.is_empty()
        || cmd.gc_sections
        || cmd.stripped
        || cmd.emit_relocs
        || cmd.icf.is_some()
        || !cmd.keep_unique.is_empty()
        || cmd.incremental
        || cmd.build_id != Default::default()
        || cmd.hash_style.is_some()
        || cmd.rpath.is_some()
        || cmd.legacy_rpath
        || cmd.relr
        || cmd.execstack.is_some()
        || cmd.eh_frame_hdr
        || cmd.interpreter.is_some()
        || cmd.soname.is_some()
        || cmd.version_script.is_some()
        || !cmd.unchecked.is_empty()
    {
        return Err(Error::Unsupported("expected an ordinary -r link without final-image options".into()));
    }
    check(&bald_validate_invocation::select_static(cmd)?, image, Some(cmd.driver))
}

fn stack(elf: &Elf<'_>) -> Option<bool> {
    elf.sections.iter().find(|s| s.name == b".note.GNU-stack").map(|s| s.flags == 4)
}

fn check(inputs: &[&[u8]], image: &[u8], driver: Option<Driver>) -> Result<Coverage, Error> {
    let objects = inputs.iter().enumerate().map(|(i, b)| object(b, Some(i))).collect::<Result<Vec<_>, _>>()?;
    let out = object(image, None)?;
    let marked = objects.iter().filter_map(stack).count();
    let executable = objects.iter().filter_map(stack).any(|x| x);
    let observed = stack(&out);
    // GNU Bald retains missing-marker legacy policy when only some
    // inputs have markers. Recent GNU ld can default those to noexec.
    // LLD's partial output always has a non-executable marker.
    let gnu = (marked != 0).then_some(executable || marked != objects.len());
    let valid = match driver {
        Some(Driver::Gnu) => observed == gnu,
        Some(Driver::Lld) => observed == Some(false),
        None => observed == gnu || observed == Some(false),
    };
    if !valid {
        return Err(Error::Contradiction("wrong partial GNU stack declaration".into()));
    }
    let discarded = groups::check(&objects, &out)?;
    let mut coverage = Coverage::default();
    let mut layout = sections::Layout::new(&out)?;
    let mut expected = Records::default();
    for (i, obj) in objects.iter().enumerate() {
        let places = layout.place(obj, &out, &mut coverage, &discarded[i])?;
        let origin = Origin::Input(&discarded[i], driver);
        expected.add(obj, &places, origin).map_err(|s| Error::Unsupported(format!("input {i}: {s}")))?;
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

/// Decode static records separately from the loader's allocated RELA/RELR tables.
pub fn parse_retained_pie(data: &[u8]) -> Result<Elf<'_>, ReadError> {
    let mut image = bald_validate_elf::parse_pie(data)?;
    image.relas = bald_validate_elf::relocations(image.kind, &image.sections, image.symbols.len())?;
    Ok(image)
}

/// Compare --emit-relocs records at independently checked live placements.
/// The caller has verified relocated bytes, fold classes and unwind records.
pub fn retained(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    locations: &Locations,
    dead: &std::collections::BTreeSet<(usize, usize)>,
    stripped: bool,
) -> Result<usize, Error> {
    sections::final_tables(image)?;
    if stripped {
        stripped_symbols(image)?;
    }
    let sites = bald_validate_frames::initial_pc_sites(image).map_err(|e| match e {
        bald_validate_frames::Error::Unsupported(s) => Error::Unsupported(s),
        bald_validate_frames::Error::Contradiction(s) => Error::Contradiction(s),
    })?;
    let mut debug = BTreeMap::new();
    for (idx, s) in image.sections.iter().enumerate().filter(|(_, s)| sections::debug(s)) {
        if debug.insert(s.name, (idx, Vec::new(), 0u64)).is_some() {
            return Err(Error::Contradiction("duplicate retained debug contribution".into()));
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut expected = Records::default();
    for (file, obj) in objects.iter().enumerate() {
        sections::profile(obj, false).map_err(Error::Unsupported)?;
        let discarded = |idx| dead.contains(&(file, idx));
        let mut places = vec![None; obj.sections.len()];
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
            if s.name == b".eh_frame" || discarded(idx) {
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
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| sections::debug(s)) {
            let (section, bytes, align) =
                debug.get_mut(s.name).ok_or_else(|| Error::Contradiction("missing retained debug section".into()))?;
            let alignment = s.align.max(1);
            *align = (*align).max(alignment);
            let offset = (bytes.len() as u64)
                .checked_next_multiple_of(alignment)
                .filter(|&offset| offset.checked_add(s.size).is_some_and(|end| end <= image.sections[*section].size))
                .ok_or_else(|| Error::Contradiction("invalid debug contribution extent".into()))?;
            bytes.resize(offset as usize, 0);
            bytes.extend_from_slice(s.data);
            places[idx] = Some(Place { section: *section, offset });
        }
        let frames = frame_sites(obj, file, locations, &sites, &mut seen, &discarded)?;
        expected
            .add(obj, &places, Origin::FinalInput(&frames, &discarded))
            .map_err(|s| Error::Unsupported(format!("input {file}: {s}")))?;
    }
    for (idx, bytes, align) in debug.into_values() {
        if image.sections[idx].align != align || align == 0 {
            return Err(Error::Contradiction("unexpected retained debug section or alignment".into()));
        }
        expected.debug_bytes(image, idx, bytes)?;
    }
    if seen.len() != sites.len() {
        return Err(Error::Contradiction("extra retained frame sites".into()));
    }
    let identity: Vec<_> = image
        .sections
        .iter()
        .enumerate()
        .map(|(section, s)| (s.flags & 2 != 0 || sections::debug(s)).then_some(Place { section, offset: 0 }))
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
    sites: &BTreeMap<u64, Site>,
    seen: &mut std::collections::BTreeSet<u64>,
    discarded: &dyn Fn(usize) -> bool,
) -> Result<BTreeMap<Site, Site>, Error> {
    let mut result = BTreeMap::new();
    for r in obj.relas.iter().filter(|r| obj.sections.get(r.section).is_some_and(|s| s.name == b".eh_frame")) {
        let sym = obj.symbols.get(r.symbol).ok_or_else(|| Error::Unsupported("unknown frame symbol".into()))?;
        if sym.section == 0 || !matches!((sym.bind, sym.kind), (0, 3) | (1, 2)) || r.kind != 2 {
            return Err(Error::Unsupported("expected PC-relative frame reference to defined code".into()));
        }
        if discarded(sym.section) {
            continue;
        }
        let pc = locations
            .get(&(file, sym.section))
            .and_then(|p| p.address.checked_add(sym.value)?.checked_add_signed(r.addend))
            .ok_or_else(|| Error::Unsupported("unplaced frame target".into()))?;
        let site =
            *sites.get(&pc).ok_or_else(|| Error::Contradiction(format!("missing retained frame for {pc:#x}")))?;
        seen.insert(pc);
        result.insert((r.section, r.offset), site);
    }
    Ok(result)
}

// GNU strip-all retains section anchors plus precisely the symbols used
// by surviving rows. Records::compare_fields checks the named targets.
fn stripped_symbols(image: &Elf<'_>) -> Result<(), Error> {
    let referenced: std::collections::BTreeSet<_> = image.relas.iter().map(|r| r.symbol).collect();
    let mut sections = std::collections::BTreeSet::new();
    for (row, s) in image.symbols.iter().enumerate().skip(1) {
        if s.kind == 3 {
            if s.bind != 0
                || s.vis != 0
                || s.size != 0
                || !s.name.is_empty()
                || !sections.insert(s.section)
                || !image.sections.get(s.section).is_some_and(|t| {
                    (t.flags & 2 != 0 || t.name == b".note.GNU-stack" && t.size == 0) && s.value == t.addr
                })
            {
                return Err(Error::Contradiction("invalid stripped section symbol".into()));
            }
        } else if !referenced.contains(&row) {
            return Err(Error::Contradiction("unexpected unreferenced symbol after stripping".into()));
        }
    }
    Ok(())
}
