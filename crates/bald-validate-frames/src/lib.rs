//! Translation checks for the compiler's x86-64 zR, zRS and zPLR unwind records.
//! Compare instructions as bytes. We check that the linker preserved the
//! compiler's rules. The correctness of the rules themselves is out of scope.
#![forbid(unsafe_code)]

mod cie;
mod except;
pub mod hosted;
use bald_validate_elf::{Elf, Section};
use except::Handlers;
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

use Error::{Contradiction, Unsupported};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame<'a> {
    common: &'a [u8],
    handlers: Option<Handlers>,
    range: u32,
    augmentation_width: u8,
    cie_header: u8,
    instructions: &'a [u8],
}

impl Frame<'_> {
    fn same_fold(&self, other: &Self) -> bool {
        Self { instructions: other.instructions, ..*self } == *other
            && same_instructions(self.instructions, other.instructions, self.augmentation_width, true)
    }
    // Compare the relocated personality by address and every other header byte directly.
    fn same_header(&self, other: &Self) -> bool {
        if self.augmentation_width != other.augmentation_width || self.cie_header != other.cie_header {
            return false;
        }
        let (header, rules) = self.common.split_at(usize::from(self.cie_header));
        let (expected, original) = other.common.split_at(usize::from(other.cie_header));
        let matches = match (self.handlers, other.handlers) {
            (None, None) => header == expected,
            (Some(a), Some(b)) if a.field == b.field => {
                let at = usize::from(a.field);
                header[..at] == expected[..at] && header[at + 4..] == expected[at + 4..]
            }
            _ => false,
        };
        matches && rules.len() <= original.len() && same_instructions(rules, original, self.cie_header, false)
    }
}

// GNU ld can trim four trailing DW_CFA_nops. LLVM can pad the final
// FDE of a section starting at either word parity. Prove the boundary.
fn same_instructions(a: &[u8], b: &[u8], width: u8, folded: bool) -> bool {
    if a == b {
        return true;
    }
    let (mut short, long) = if a.len() < b.len() { (a, b) } else { (b, a) };
    // The omitted fixed prefix is eight bytes for a CIE and 16 for an FDE.
    let residue = (short.len() + usize::from(width)) % 8;
    if !(residue == 4 || folded && residue == 0) || long.strip_prefix(short) != Some(&[0; 4]) {
        return false;
    }
    while !short.is_empty() {
        short = match short {
            [0 | 0x0a | 0x0b | 0x40..=0x7f | 0xc0..=0xff, tail @ ..] => tail,
            [2, _, tail @ ..] => tail,          // advance_loc1
            [3, _, _, tail @ ..] => tail,       // advance_loc2
            [4, _, _, _, _, tail @ ..] => tail, // advance_loc4
            [0x0d | 0x0e | 0x80..=0xbf, 0..=0x7f, tail @ ..] => tail,
            [0x0c, 0..=0x7f, 0..=0x7f, tail @ ..] => tail, // def_cfa
            _ => return false,
        };
    }
    true
}

struct Record<'a> {
    offset: usize,
    cie: usize,
    initial: i32,
    frame: Frame<'a>,
}

impl Record<'_> {
    fn addresses(&self, base: u64) -> Result<(u64, u64), &'static str> {
        let record = base.checked_add(self.offset as u64).ok_or("record address overflow")?;
        let pc = record.checked_add(8).and_then(|v| v.checked_add_signed(self.initial.into())).ok_or("PC overflow")?;
        Ok((record, pc))
    }
}

fn word(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    Ok(u32::from_le_bytes(bytes.get(at..at + 4).ok_or("truncated word")?.try_into().unwrap()))
}

// DWARF32 lengths. Each FDE points backwards from its CIE pointer field
// to the start of a previously decoded CIE, never to a substring of one.
// Stream the output. A self-link can have nearly a million FDEs even
// when only one object's exception tables need new placements.
fn records(
    bytes: &[u8],
    require_terminator: bool,
    address: Option<u64>,
) -> impl Iterator<Item = Result<Record<'_>, &'static str>> {
    let mut common = BTreeMap::new();
    let mut cursor = 0;
    let mut terminated = false;
    let mut read = move || {
        while cursor < bytes.len() {
            let offset = cursor;
            let size = word(bytes, offset)? as usize;
            let base = offset + 4;
            if size == 0 {
                if base != bytes.len() {
                    return Err("data after terminator");
                }
                terminated = true;
                break;
            }
            // Assembly can pack adjacent FDEs on byte boundaries. DWARF32 counts bytes.
            if size >= 0xffff_fff0 {
                return Err("unsupported length");
            }
            let body = bytes[base..].get(..size).ok_or("truncated record")?;
            cursor = base + size;
            if require_terminator && cursor == bytes.len() {
                return Err("missing terminator");
            }
            let id = word(body, 0)? as usize;
            if id == 0 {
                let bytes = &body[4..];
                let (header, handler) = cie::parse(bytes, offset, address)?;
                common.insert(offset, (bytes, header, handler, false));
            } else {
                let target = base.checked_sub(id).ok_or("invalid common record pointer")?;
                let (cie, header, handler, used) = common.get_mut(&target).ok_or("missing common record")?;
                *used = true;
                let initial = word(body, 4)? as i32;
                let range = word(body, 8)?;
                if range > i32::MAX as u32 {
                    return Err("invalid range");
                }
                let mut instructions = &body[12..];
                let size = cie::unsigned(&mut instructions)?;
                let width = body.len() - 12 - instructions.len();
                let handlers = match (*handler, size) {
                    (None, 0) => None,
                    (Some(h), 4) => {
                        let value = word(instructions, 0)?;
                        let lsda = except::pointer(address, offset + 16 + width, value, h.indirect)?;
                        instructions = &instructions[4..];
                        Some(Handlers { indirect: h.indirect, personality: h.address, field: h.field, lsda })
                    }
                    _ => return Err("invalid frame augmentation"),
                };
                let frame = Frame {
                    common: cie,
                    cie_header: *header,
                    handlers,
                    range,
                    instructions,
                    augmentation_width: width as u8,
                };
                return Ok(Some(Record { offset, cie: target, initial, frame }));
            }
        }
        if require_terminator && !terminated {
            return Err("missing terminator");
        }
        if common.values().any(|(_, _, _, used)| !used) {
            return Err("unreferenced common record");
        }
        Ok(None)
    };
    let mut done = false;
    std::iter::from_fn(move || {
        if done {
            return None;
        }
        let result = read().transpose();
        done = !matches!(result, Some(Ok(_)));
        result
    })
}

fn section<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Option<(usize, Section<'a>)>, &'static str> {
    let mut found = elf.sections.iter().copied().enumerate().filter(|(_, s)| s.name == name);
    let Some((index, s)) = found.next() else { return Ok(None) };
    // LLVM emits SHT_X86_64_UNWIND. GNU mode can preserve it in the image.
    let unwind = name == b".eh_frame" && s.kind == 0x7000_0001;
    if found.next().is_some() || s.kind != 1 && !unwind || s.flags != 2 || s.size != s.data.len() as u64 {
        return Err("duplicate or invalid section");
    }
    Ok(Some((index, s)))
}

struct Source<'a> {
    function: Option<usize>,
    code: usize,
    delta: u64,
    frame: Frame<'a>,
    // Personality symbol, LSDA section symbol and section index.
    refs: Option<(usize, usize, usize)>,
}

fn sources<'a>(obj: &Elf<'a>) -> Result<Vec<Source<'a>>, &'static str> {
    let Some((idx, s)) = section(obj, b".eh_frame")? else { return Ok(Vec::new()) };
    let mut relas = BTreeMap::new();
    for r in obj.relas.iter().filter(|r| r.section == idx) {
        if relas.insert(r.offset, r).is_some() {
            return Err("duplicate frame relocation");
        }
    }
    // Shared CIE references may be consumed by several live functions.
    let mut used = std::collections::BTreeSet::new();
    let mut relocation = |at: usize, kind| {
        used.insert(at);
        relas.get(&(at as u64)).copied().filter(|r| r.kind == kind).ok_or("missing or incompatible frame relocation")
    };
    let mut result = Vec::new();
    let mut tables = None;
    for row in records(s.data, false, None) {
        let Record { offset, cie, mut frame, .. } = row?;
        let r = relocation(offset + 8, 2)?;
        let sym = obj.symbols.get(r.symbol).ok_or("missing symbol")?;
        let code = obj.sections.get(sym.section).ok_or("missing code section")?;
        let (delta, function) = match (sym.bind, sym.kind, sym.value) {
            (0, 3, 0) => (u64::try_from(r.addend).map_err(|_| "negative PC offset")?, None),
            (1, 2, value) if r.addend == 0 && sym.size == u64::from(frame.range) => (value, Some(r.symbol)),
            _ => return Err("expected a section or a strong whole function for the frame PC"),
        };
        if code.flags & 6 != 6 || delta.checked_add(u64::from(frame.range)).is_none_or(|end| end > code.size) {
            return Err("expected a range within an executable section");
        }
        // A section-relative FDE for an empty code section covers no PC.
        // Its initial-location relocation was checked above. Keep range
        // relocations unexplained and reject an emitted FDE on fresh links.
        if frame.range == 0 {
            if code.size != 0 || function.is_some() || frame.handlers.is_some() {
                return Err("unexpected empty FDE");
            }
            continue;
        }
        let refs = if let Some(h) = &mut frame.handlers {
            let kind = if h.indirect { 2 } else { 10 };
            let personality = relocation(cie + 8 + usize::from(h.field), kind)?;
            let table = relocation(offset + 16 + usize::from(frame.augmentation_width), kind)?;
            let tables = tables.get_or_insert_with(|| bald_validate_lsda::Tables::new(obj));
            let index = tables.add(personality, table, h.indirect, frame.range)?;
            h.lsda = u64::try_from(table.addend).map_err(|_| "negative LSDA offset")?;
            Some((personality.symbol, table.symbol, index))
        } else {
            None
        };
        result.push(Source { function, code: sym.section, delta, frame, refs });
    }
    if let Some(tables) = tables {
        tables.finish()?;
    }
    if used.len() != relas.len() {
        return Err("unexplained frame relocation");
    }
    Ok(result)
}

/// Logical GC edges from protected code to its personality and exception
/// table. An FDE's reference to its code does not itself make the code live.
pub fn exception_edges(obj: &Elf<'_>) -> Result<Vec<(usize, usize)>, &'static str> {
    let mut edges = Vec::new();
    for source in sources(obj)? {
        if let Some((personality, table, _)) = source.refs {
            edges.extend([(source.code, personality), (source.code, table)]);
        }
    }
    Ok(edges)
}

fn inputs<'a>(
    objects: &[Elf<'a>],
    address: impl Fn(usize, usize) -> Option<u64>,
    symbol: impl Fn(usize, usize) -> Result<u64, Error>,
) -> Result<BTreeMap<u64, Frame<'a>>, Error> {
    // Compare whole frame sets, including absent FDEs and resolved handlers.
    let mut classes = BTreeMap::<_, Vec<(u64, Frame<'a>)>>::new();
    for (file, obj) in objects.iter().enumerate() {
        let bad = |why: &str| Unsupported(format!("input {file} .eh_frame: {why}"));
        let mut by_section = BTreeMap::new();
        for source in sources(obj).map_err(bad)? {
            by_section.entry(source.code).or_insert_with(Vec::new).push(source);
        }
        for (code, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.flags & 6 == 6 && s.size != 0) {
            let Some(start) = address(file, code) else { continue };
            // Most sections have just one FDE. Avoid allocating a whole
            // tree node for each while preserving PC order for folds.
            let sources = by_section.remove(&code).unwrap_or_default();
            let mut frames = Vec::with_capacity(sources.len());
            for Source { function, delta, mut frame, refs, .. } in sources {
                let pc = start.checked_add(delta).ok_or_else(|| bad("address overflow"))?;
                if let Some(row) = function
                    && symbol(file, row)? != pc
                {
                    return Err(Contradiction("frame names a different function definition".into()));
                }
                if let (Some((personality, _, index)), Some(h)) = (refs, &mut frame.handlers) {
                    h.personality = symbol(file, personality)?;
                    h.lsda = address(file, index)
                        .and_then(|base| base.checked_add(h.lsda))
                        .ok_or_else(|| Contradiction("missing or overflowing live LSDA".into()))?;
                }
                frames.push((pc, frame));
            }
            frames.sort_unstable_by_key(|&(pc, _)| pc);
            if frames.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(bad("duplicate PC"));
            }
            let key = (start, s.size);
            if let Some(prior) = classes.get(&key) {
                if prior.len() != frames.len()
                    || prior.iter().zip(&frames).any(|((pc, a), (q, b))| pc != q || !a.same_fold(b))
                {
                    return Err(Contradiction(format!(".eh_frame: folded functions disagree at {start:#x}")));
                }
            } else {
                classes.insert(key, frames);
            }
        }
    }
    let mut expected = BTreeMap::new();
    for (pc, frame) in classes.into_values().flatten() {
        if expected.insert(pc, frame).is_some() {
            return Err(Unsupported("overlapping .eh_frame ranges".into()));
        }
    }
    let mut end = 0;
    for (&pc, frame) in &expected {
        if pc < end {
            return Err(Unsupported("overlapping .eh_frame ranges".into()));
        }
        end = pc.checked_add(u64::from(frame.range)).ok_or_else(|| Contradiction(".eh_frame overflow".into()))?;
    }
    Ok(expected)
}

fn header(h: Section<'_>, base: u64, index: &BTreeMap<u64, u64>) -> Result<(), &'static str> {
    // Version 1, PC-relative sdata4 frame pointer, udata4 count and
    // data-relative sdata4 binary search table sorted by initial PC.
    let data = h.data;
    if !data.starts_with(&[1, 0x1b, 3, 0x3b]) {
        return Err("invalid encoding");
    }
    let address = |field: usize, origin: u64| {
        origin.checked_add_signed(i64::from(word(data, field)? as i32)).ok_or("address overflow")
    };
    if address(4, h.addr.checked_add(4).ok_or("header overflow")?)? != base {
        return Err("wrong frame pointer");
    }
    if word(data, 8)? as usize != index.len() || data.len() != 12 + 8 * index.len() {
        return Err("wrong table size");
    }
    for (i, (&pc, &record)) in index.iter().enumerate() {
        if address(12 + i * 8, h.addr)? != pc || address(16 + i * 8, h.addr)? != record {
            return Err("incorrect or unsorted search entry");
        }
    }
    Ok(())
}

/// Locate initial PC fields in a fresh image, after CIE sharing and
/// record resizing. The key is the decoded PC. The value is the output
/// section index and field offset. Never use retained RELAs to identify
/// their own sites. The caller still needs the full frame check.
pub fn initial_pc_sites(image: &Elf<'_>) -> Result<BTreeMap<u64, (usize, u64)>, Error> {
    let bad = |why: &str| Contradiction(format!(".eh_frame: {why}"));
    let mut sites = BTreeMap::new();
    if let Some((idx, s)) = section(image, b".eh_frame").map_err(bad)? {
        for row in records(s.data, false, Some(s.addr)) {
            let row = row.map_err(bad)?;
            let (_, pc) = row.addresses(s.addr).map_err(bad)?;
            if row.frame.range == 0 || sites.insert(pc, (idx, row.offset as u64 + 8)).is_some() {
                return Err(bad("inactive or duplicate initial PC"));
            }
        }
    }
    Ok(sites)
}

/// Recover candidate placements of an edited object’s exception tables.
/// Match live frame records to independently placed code. A retired frame
/// can have the same PC and a stale pointer, so never use it as an anchor.
/// The caller must establish non-overlap, legal storage and all table bytes
/// and relocations, then run `check_resolved` for full frame correspondence.
pub fn lsda_anchors(
    object: &Elf<'_>,
    image: &Elf<'_>,
    address: impl Fn(usize) -> Option<u64>,
) -> Result<BTreeMap<usize, u64>, Error> {
    let bad = |why: &str| Contradiction(format!(".eh_frame LSDA placement: {why}"));
    let mut needed = BTreeMap::new();
    for Source { code, delta, frame, refs, .. } in
        sources(object).map_err(|why| Unsupported(format!("input .eh_frame: {why}")))?
    {
        let (Some((_, _, index)), Some(handler)) = (refs, frame.handlers) else { continue };
        let Some(start) = address(code) else { continue };
        let pc = start.checked_add(delta).ok_or_else(|| bad("code address overflow"))?;
        if needed.insert(pc, (index, handler, frame.range, false)).is_some() {
            return Err(bad("duplicate input PC"));
        }
    }
    let mut bases = BTreeMap::new();
    if needed.is_empty() {
        return Ok(bases);
    }
    let (_, unwind) = section(image, b".eh_frame").map_err(bad)?.ok_or_else(|| bad("missing output"))?;
    for row in records(unwind.data, true, Some(unwind.addr)) {
        let row = row.map_err(bad)?;
        if row.frame.range == 0 {
            continue;
        }
        let (_, pc) = row.addresses(unwind.addr).map_err(bad)?;
        let Some((index, handler, range, seen)) = needed.get_mut(&pc) else { continue };
        let actual = row.frame.handlers.ok_or_else(|| bad("missing handler"))?;
        if *seen || row.frame.range != *range || actual.indirect != handler.indirect {
            return Err(bad("duplicate or incompatible live frame"));
        }
        *seen = true;
        let base = actual.lsda.checked_sub(handler.lsda).ok_or_else(|| bad("offset underflow"))?;
        let table = object.sections[*index];
        if !base.is_multiple_of(table.align.max(1)) || base.checked_add(table.size).is_none() {
            return Err(bad("misaligned or overflowing contribution"));
        }
        if bases.insert(*index, base).is_some_and(|prior| prior != base) {
            return Err(bad("inconsistent pointers into one table"));
        }
    }
    if needed.values().any(|(_, _, _, seen)| !seen) {
        return Err(bad("missing live frame"));
    }
    Ok(bases)
}

type Placement = ((usize, usize), usize, u64);

/// crtbeginT.o labels an empty .eh_frame contribution for static
/// registration. The marker follows all live FDEs from earlier objects.
/// Locate their end by PC identity and actual record boundaries, since
/// sharing CIEs and trimming alignment can change the byte count.
pub fn registration_start(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
) -> Result<Option<Placement>, Error> {
    let mut markers = objects
        .iter()
        .enumerate()
        .flat_map(|(file, obj)| obj.symbols.iter().filter(|s| s.name == b"__EH_FRAME_BEGIN__").map(move |s| (file, s)));
    let Some((file, marker)) = markers.next() else { return Ok(None) };
    if markers.next().is_some()
        || image.kind != 2
        || (marker.bind, marker.kind, marker.vis, marker.value, marker.size) != (0, 1, 0, 0, 0)
        || !objects[file]
            .sections
            .get(marker.section)
            .is_some_and(|s| s.name == b".eh_frame" && s.kind == 1 && s.flags == 2 && s.size == 0)
    {
        return Err(Unsupported("expected one empty CRT frame registration marker".into()));
    }
    let bad = |why: &str| Contradiction(format!("__EH_FRAME_BEGIN__: {why}"));
    let (index, output) = section(image, b".eh_frame").map_err(bad)?.ok_or_else(|| bad("missing output"))?;
    let mut preceding = std::collections::BTreeSet::new();
    for (prior, obj) in objects[..file].iter().enumerate() {
        for source in sources(obj).map_err(|why| Unsupported(format!("input {prior} .eh_frame: {why}")))? {
            if let Some(base) = address(prior, source.code) {
                preceding.insert(base.checked_add(source.delta).ok_or_else(|| bad("PC overflow"))?);
            }
        }
    }
    let mut value = output.addr;
    if !preceding.is_empty() {
        for row in records(output.data, false, Some(output.addr)) {
            let record = row.map_err(bad)?;
            if preceding.is_empty() {
                continue;
            }
            let (at, pc) = record.addresses(output.addr).map_err(bad)?;
            if !preceding.remove(&pc) {
                return Err(bad("unexpected record before marker"));
            }
            if preceding.is_empty() {
                let size = word(output.data, record.offset).map_err(bad)?;
                value = at.checked_add(4 + u64::from(size)).ok_or_else(|| bad("record overflow"))?;
            }
        }
        if !preceding.is_empty() {
            return Err(bad("missing record before marker"));
        }
    }
    Ok(Some(((file, marker.section), index, value)))
}

/// Check every live FDE and return their number. The enclosing validator
/// checks section mappings and passes the load address of each live input
/// code section, or None for discarded code. Replaced images require the
/// search table and may retain inactive records with zero range.
pub fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    replaced: bool,
) -> Result<usize, Error> {
    check_header(objects, image, address, replaced, replaced)
}

/// A fresh link can request a search table without enabling retired records.
pub fn check_header(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    replaced: bool,
    requested: bool,
) -> Result<usize, Error> {
    check_resolved(
        objects,
        image,
        address,
        |_, _| Err(Unsupported("need personality binding".into())),
        replaced,
        requested,
    )
}

/// Resolve a personality via the ordinary winning definition. For
/// indirect encodings the referenced slot is an ordinary data contribution.
pub fn check_resolved(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    symbol: impl Fn(usize, usize) -> Result<u64, Error>,
    replaced: bool,
    requested: bool,
) -> Result<usize, Error> {
    let mut required = inputs(objects, address, symbol)?;
    // PLT0 pushes an extra word. Inside each lazy entry the stack
    // changes at byte 11 (classic) or 9 (IBT). The split call entries
    // themselves never push. Dispatch independently checks both tables.
    // A standalone DSO can carry a synthetic PLT frame alongside
    // ordinary input frames even without a search table.
    if (requested || image.kind == 3 && image.entry == 0 && !required.is_empty())
        && let Some(plt) = image.sections.iter().find(|s| s.name == b".plt")
    {
        let calls = image.sections.iter().find(|s| s.name == b".plt.sec");
        let mut add = |s: &Section<'_>, instructions| {
            let frame = Frame {
                common: b"\x01zR\0\x01\x78\x10\x01\x1b\x0c\x07\x08\x90\x01\0\0",
                handlers: None,
                augmentation_width: 1,
                cie_header: 9,
                range: u32::try_from(s.size).map_err(|_| Unsupported("oversized PLT".into()))?,
                instructions,
            };
            if required.insert(s.addr, frame).is_some() {
                return Err(Contradiction("PLT overlaps input FDE".into()));
            }
            Ok(())
        };
        if let Some(calls) = calls {
            add(plt, b"\x0e\x10\x46\x0e\x18\x4a\x0f\x0b\x77\x08\x80\0\x3f\x1a\x39\x2a\x33\x24\x22")?;
            add(calls, &[0; 3])?;
        } else {
            add(plt, b"\x0e\x10\x46\x0e\x18\x4a\x0f\x0b\x77\x08\x80\0\x3f\x1a\x3b\x2a\x33\x24\x22")?;
        }
    }
    let bad = |why: &str| Contradiction(format!(".eh_frame: {why}"));
    let bad_header = |why: &str| Contradiction(format!(".eh_frame_hdr: {why}"));
    let table = section(image, b".eh_frame_hdr").map_err(bad_header)?;
    let Some((_, s)) = section(image, b".eh_frame").map_err(bad)? else {
        return if required.is_empty() && table.is_none() { Ok(0) } else { Err(bad("missing section")) };
    };

    let mut index = BTreeMap::new();
    if s.kind != 1 && !objects.iter().flat_map(|o| &o.sections).any(|t| t.name == s.name && t.kind == s.kind) {
        return Err(bad("unexpected section type"));
    }
    let crt_end =
        objects.iter().flat_map(|obj| &obj.symbols).any(|s| matches!(s.name, b"__FRAME_END__" | b"__EH_FRAME_BEGIN__"));
    for row in records(s.data, replaced || crt_end, Some(s.addr)) {
        let row = row.map_err(bad)?;
        if replaced && row.frame.range == 0 {
            continue;
        }
        let (record, pc) = row.addresses(s.addr).map_err(bad)?;
        let frame = row.frame;
        let Some(expected) = required.remove(&pc) else {
            return Err(Contradiction(format!(".eh_frame: unexpected or duplicate FDE at PC {pc:#x}")));
        };
        if frame.handlers != expected.handlers {
            return Err(Contradiction(format!(".eh_frame: wrong personality or LSDA at PC {pc:#x}")));
        }
        if !frame.same_header(&expected)
            || frame.range != expected.range
            || if frame.handlers.is_some() {
                frame.instructions != expected.instructions
            } else {
                !same_instructions(frame.instructions, expected.instructions, frame.augmentation_width, false)
            }
        {
            return Err(Contradiction(format!(".eh_frame: wrong range, common record or instructions at PC {pc:#x}")));
        }
        index.insert(pc, record);
    }
    if let Some((&pc, _)) = required.first_key_value() {
        return Err(Contradiction(format!(".eh_frame: missing FDE at PC {pc:#x}")));
    }
    if requested {
        let (_, h) = table.ok_or_else(|| bad_header("missing table"))?;
        header(h, s.addr, &index).map_err(bad_header)?;
    } else if table.is_some() {
        return Err(Unsupported("unexpected .eh_frame_hdr".into()));
    }
    Ok(index.len())
}
