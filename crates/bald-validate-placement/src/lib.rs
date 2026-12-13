//! Placement evidence for the independent static ELF checker.
//!
//! The caller computes live input contributions, checks load mappings, and
//! checks symbols, fields and bytes at the returned addresses. Never use
//! output symbols to decide *which* contributions to check.
#![forbid(unsafe_code)]

pub mod forward;
pub mod ordinary;

use forward::Forwarders;

use bald_validate_elf::{Elf, Section, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Location {
    pub output: usize,
    pub address: u64,
}

type Input = (usize, usize);
pub type Locations = BTreeMap<Input, Location>;
type Families = BTreeMap<Input, &'static [u8]>;

fn key<'a>(s: &Symbol<'a>, lld: bool) -> Option<(bool, &'a [u8])> {
    // LLD localizes a hidden global and retains its visibility.
    let local = s.bind == 0 && !(lld && s.vis == 2);
    (s.section != 0 && s.kind <= 2 && !s.name.is_empty() && !(local && s.name.starts_with(b".L")))
        .then_some((local, s.name))
}

// A named symbol partway through a contribution works as well as a
// whole-section function. Ignore ambiguous names (e.g. losing weak
// definitions and repeated local names). Require all unambiguous hints
// to agree on the base. The binding checker independently verifies the
// rest of the symbol table, including selected definitions.
fn anchors(objects: &[Elf<'_>], image: &Elf<'_>, live: &Families, lld: bool) -> Result<Locations, Error> {
    let mut hints = BTreeMap::new();
    for (file, obj) in objects.iter().enumerate() {
        for s in &obj.symbols {
            let input = (file, s.section);
            if live.contains_key(&input)
                && let Some(k) = key(s, lld)
            {
                hints.entry(k).and_modify(|candidate| *candidate = None).or_insert(Some((input, s)));
            }
        }
    }
    let mut emitted = BTreeMap::new();
    for s in &image.symbols {
        if let Some(k) = key(s, lld)
            && hints.get(&k).is_some_and(Option::is_some)
            && emitted.insert(k, s).is_some()
        {
            return Err(Error::Contradiction(format!(
                "duplicate placement anchor {:?}",
                String::from_utf8_lossy(s.name)
            )));
        }
    }
    let mut locations = Locations::new();
    for (k, candidate) in hints {
        let Some((id, s)) = candidate else { continue };
        let Some(sym) = emitted.get(&k) else {
            let kind = if s.kind == 2 { "function" } else { "symbol" };
            return Err(Error::Contradiction(format!("missing live {kind} {:?}", String::from_utf8_lossy(s.name))));
        };
        let address = sym.value.checked_sub(s.value).ok_or_else(|| Error::Contradiction("anchor underflow".into()))?;
        let location = Location { output: sym.section, address };
        let bind = if lld && s.vis == 2 { 0 } else { s.bind };
        if (sym.bind, sym.kind, sym.size, sym.vis) != (bind, s.kind, s.size, s.vis)
            || locations.insert(id, location).is_some_and(|other| other != location)
        {
            return Err(Error::Contradiction(format!(
                "inconsistent placement anchor {:?}",
                String::from_utf8_lossy(s.name)
            )));
        }
    }
    Ok(locations)
}

fn code_padding(address: u64, gap: &[u8], next_align: u64) -> bool {
    let traps = |bytes: &[u8]| bytes.iter().all(|&b| b == 0xcc);
    // A two-byte alignment NOP may remain immediately before a retired slot.
    traps(gap)
        || address % 16 == 14 && gap.strip_prefix(&[0x66, 0x90]).is_some_and(traps)
        || gap.len() as u64 == address.wrapping_neg() % next_align && ordinary::code_alignment_padding(gap)
}

struct Output {
    retained: bool,
    family: &'static [u8],
    // (section-relative start, exclusive end, required alignment)
    ranges: Vec<(u64, u64, u64)>,
}

impl Output {
    fn new(s: &Section<'_>, merged_only: bool) -> Result<Self, Error> {
        let family = match (s.name, s.kind, s.flags) {
            (b".text" | b".bald.text", 1, 6) => b".text".as_slice(),
            (b".data" | b".bald.data", 1, 3) => b".data",
            (b".bss", 8, 3) => b".bss",
            (b".data.rel.ro", 1, 3) => b".data.rel.ro",
            (b".rodata" | b".bald.rodata", 1, 2) => b".rodata",
            (b".rodata", 1, 0x20_0002) if s.entsize == 0 => b".rodata",
            (b".rodata", 1, 50) if merged_only && s.entsize == 1 => b".rodata",
            _ => {
                return Err(Error::Contradiction(format!(
                    "invalid output section {:?}",
                    String::from_utf8_lossy(s.name)
                )));
            }
        };
        if s.addr.checked_add(s.size).is_none() || (s.kind != 8 && s.data.len() as u64 != s.size) {
            return Err(Error::Contradiction("invalid output extent".into()));
        }
        Ok(Self { family, retained: false, ranges: Vec::new() })
    }

    fn check(
        &mut self,
        s: &Section<'_>,
        previous: Option<(&Elf<'_>, &Forwarders)>,
        forwarding: &mut Forwarders,
        allow_jumps: bool,
    ) -> Result<(), Error> {
        // The LLD driver can propagate SHF_GNU_RETAIN. Only a live
        // nonempty input placed in this same output can justify the bit.
        if s.flags & 0x20_0000 != 0 && !self.retained {
            return Err(Error::Contradiction("retained output without retained input".into()));
        }
        self.ranges.sort_unstable();
        self.ranges.push((s.size, s.size, 1));
        let code = self.family == b".text";
        // Retiring or shrinking a contribution can leave its data in the
        // old slot. They can explain a hole, never a current contribution.
        // The entire hole must be zero or identical to that range of the
        // checked predecessor. Never search for similar bytes elsewhere.
        let prior = previous.and_then(|(image, _)| {
            image
                .sections
                .iter()
                .find(|p| (p.name, p.addr, p.offset, p.flags, p.kind) == (s.name, s.addr, s.offset, s.flags, s.kind))
        });
        let mut cursor = 0;
        for &(start, stop, align) in &self.ranges {
            if cursor > start {
                let what = if code { "functions" } else { "data contributions" };
                return Err(Error::Contradiction(format!("overlapping {what}")));
            }
            // The mapping checker requires NOBITS to be in zero-fill memory.
            if s.kind != 8 {
                let range = cursor as usize..start as usize;
                let gap = &s.data[range.clone()];
                if code && !code_padding(s.addr + cursor, gap, align) {
                    if !allow_jumps || s.name != b".text" || previous.is_some() && prior.is_none() {
                        return Err(Error::Contradiction("unexplained bytes in re-placed code".into()));
                    }
                    forwarding.record(s.addr + cursor, gap, previous.map(|(_, f)| f))?;
                }
                if !code && gap.iter().any(|&b| b != 0) {
                    let why = format!(
                        "unexplained bytes in {:?} at {cursor:#x}..{start:#x}",
                        String::from_utf8_lossy(s.name)
                    );
                    if !matches!(self.family, b".rodata" | b".data") {
                        return Err(Error::Contradiction(why));
                    }
                    if previous.is_none() {
                        return Err(Error::Unsupported(format!("{why}, need checked retirement history")));
                    }
                    if prior.and_then(|p| p.data.get(range)) != Some(gap) {
                        return Err(Error::Contradiction(why));
                    }
                }
            }
            cursor = stop;
        }
        Ok(())
    }
}

/// Recover one placement per nonempty live ordinary contribution in an
/// unstripped incremental image. `live` comes from the input layout, with
/// (file, section) identities and canonical output families. `merged` holds
/// independently verified (output section, start, exclusive end) offsets.
/// Unwind and property sections have their own checkers.
pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    live: impl IntoIterator<Item = (Input, &'static [u8])>,
    merged: &[(usize, u64, u64)],
) -> Result<Locations, Error> {
    locate_with_history(objects, image, live, merged, None)
}

/// As [`locate`], also allowing retained initialized data from the immediately
/// preceding image. The caller must first validate that image with its own
/// ordered inputs, checking further predecessors back to a clean baseline.
pub fn locate_with_history(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    live: impl IntoIterator<Item = (Input, &'static [u8])>,
    merged: &[(usize, u64, u64)],
    previous: Option<&Elf<'_>>,
) -> Result<Locations, Error> {
    let disabled = Forwarders::default();
    locate_accounted(objects, image, live, merged, previous.map(|elf| (elf, &disabled)), false, |_| false).map(|p| p.0)
}

/// The caller checks generated loader sections and verifies all selected
/// definitions, including any hidden globals localized by the LLD driver.
pub fn locate_accounted(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    live: impl IntoIterator<Item = (Input, &'static [u8])>,
    merged: &[(usize, u64, u64)],
    previous: Option<(&Elf<'_>, &Forwarders)>,
    lld: bool,
    generated: impl Fn(&[u8]) -> bool,
) -> Result<(Locations, Forwarders), Error> {
    let mut seen = BTreeSet::new();
    let mut outputs = BTreeMap::new();
    for (idx, s) in image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
        if generated(s.name)
            || matches!(
                s.name,
                b".eh_frame" | b".eh_frame_hdr" | b".note.gnu.property" | b".note.gnu.build-id" | b".got" | b".got.plt"
            )
        {
            continue;
        }
        if !seen.insert(s.name) {
            return Err(Error::Contradiction(format!("duplicate output section {idx}")));
        }
        outputs.insert(idx, Output::new(s, merged.contains(&(idx, 0, s.size)))?);
    }
    for &(idx, start, end) in merged {
        let out = outputs.get_mut(&idx).ok_or_else(|| Error::Contradiction("missing merge pool output".into()))?;
        if image.sections[idx].name != b".rodata" || start >= end || end > image.sections[idx].size {
            return Err(Error::Contradiction("invalid merge pool placement".into()));
        }
        out.ranges.push((start, end, 1));
    }

    let mut families = Families::new();
    for (input, family) in live {
        if families.insert(input, family).is_some() {
            return Err(Error::Contradiction("duplicate live contribution".into()));
        }
    }
    let locations = anchors(objects, image, &families, lld)?;
    for (id @ (file, idx), family) in families {
        let s = objects
            .get(file)
            .and_then(|o| o.sections.get(idx))
            .ok_or_else(|| Error::Contradiction("unknown live contribution".into()))?;
        let Some(&Location { output, address }) = locations.get(&id) else {
            if s.size == 0 {
                continue;
            }
            return Err(Error::Unsupported(format!("input {file}, section {idx}: no unique placement anchor")));
        };
        let out = outputs
            .get_mut(&output)
            .ok_or_else(|| Error::Contradiction(format!("input {file}, section {idx}: missing placement section")))?;
        // A data initializer changed to zero may be compiled to NOBITS.
        // A patch may keep that object in writable file-backed data. In
        // this direction alone, require every materialized byte to be zero.
        let materialized = family == b".bss" && s.kind == 8 && out.family == b".data";
        if family != out.family && !materialized {
            return Err(Error::Contradiction(format!("input {file}, section {idx}: wrong output family")));
        }
        let dest = image.sections[output];
        let align = s.align.max(1);
        let offset = address.wrapping_sub(dest.addr);
        if offset > dest.size || s.size > dest.size - offset || !address.is_multiple_of(align) {
            return Err(Error::Contradiction(format!("input {file}, section {idx}: invalid contribution range")));
        }
        if materialized && dest.data[offset as usize..(offset + s.size) as usize].iter().any(|&b| b != 0) {
            return Err(Error::Contradiction(format!("input {file}, section {idx}: nonzero materialized BSS")));
        }
        if s.size != 0 {
            out.retained |= s.flags & 0x20_0000 != 0;
            out.ranges.push((offset, offset + s.size, align));
        }
    }
    let allow_jumps = lld && image.kind == 3;
    let mut forwarding =
        if allow_jumps { Forwarders::collect(objects, image, &locations) } else { Forwarders::default() };
    for (idx, mut out) in outputs {
        out.check(&image.sections[idx], previous, &mut forwarding, allow_jumps)?;
    }
    Ok((locations, forwarding))
}
