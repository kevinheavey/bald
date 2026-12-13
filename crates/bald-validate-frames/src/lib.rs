//! Translation checks for the compiler's x86-64 zR, zRS and zPLR unwind records.
//! Compare instructions as bytes. We check that the linker preserved the
//! compiler's rules. The correctness of the rules themselves is out of scope.
#![forbid(unsafe_code)]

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

#[derive(Debug, PartialEq, Eq)]
struct Frame<'a> {
    common: &'a [u8],
    handlers: Option<Handlers>,
    range: u32,
    instructions: &'a [u8],
}

// GNU ld may align an FDE to four bytes instead of eight by omitting
// four trailing DW_CFA_nops. Only allow the difference at a known opcode
// boundary. A zero byte can also be the final operand of a real instruction.
fn same_instructions(a: &[u8], b: &[u8]) -> bool {
    if a == b {
        return true;
    }
    let (mut short, long) = if a.len() < b.len() { (a, b) } else { (b, a) };
    // 17 bytes precede the instructions in the supported zR FDE.
    if short.len() % 8 != 3 || long.strip_prefix(short) != Some(&[0; 4]) {
        return false;
    }
    while !short.is_empty() {
        short = match short {
            [0 | 0x40..=0x7f, tail @ ..] => tail, // nop or advance_loc
            [0x0e, 0..=0x7f, tail @ ..] => tail,  // def_cfa_offset with a one-byte ULEB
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

fn word(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    Ok(u32::from_le_bytes(bytes.get(at..at + 4).ok_or("truncated word")?.try_into().unwrap()))
}

// DWARF32 lengths. Each FDE points backwards from its CIE pointer field
// to the start of a previously decoded CIE, never to a substring of one.
fn records(bytes: &[u8], require_terminator: bool, address: Option<u64>) -> Result<Vec<Record<'_>>, &'static str> {
    let mut common = BTreeMap::new();
    let mut frames = Vec::new();
    let mut offset = 0;
    let mut terminated = false;
    while offset < bytes.len() {
        let size = word(bytes, offset)? as usize;
        let base = offset + 4;
        if size == 0 {
            if base != bytes.len() {
                return Err("data after terminator");
            }
            terminated = true;
            break;
        }
        if size >= 0xffff_fff0 || !size.is_multiple_of(4) {
            return Err("unsupported length");
        }
        let body = bytes[base..].get(..size).ok_or("truncated record")?;
        let id = word(body, 0)? as usize;
        if id == 0 {
            // x86-64 DWARF v1, code/data alignments 1/-8, RIP = 16,
            // PC-relative sdata4 PCs. zPLR also names a personality and
            // the encoding of the language-specific data pointer.
            // S marks a signal trampoline. Preserve it in the comparison.
            let (instructions, handler) = if body[4..].starts_with(b"\x01zR\0\x01\x78\x10\x01\x1b")
                || body[4..].starts_with(b"\x01zRS\0\x01\x78\x10\x01\x1b")
            {
                (&body[4..], None)
            } else if body[4..].starts_with(b"\x01zPLR\0\x01\x78\x10\x07") && body.len() >= 21 {
                let indirect = match (body[14], body[19], body[20]) {
                    (3, 3, 0x1b) => false,
                    (0x9b, 0x1b, 0x1b) => true,
                    _ => return Err("unsupported personality or LSDA encoding"),
                };
                let ptr = except::pointer(address, offset + 19, word(body, 15)?, indirect)?;
                (&body[21..], Some((indirect, ptr)))
            } else {
                return Err("unsupported common record encoding");
            };
            common.insert(offset, (instructions, handler, false));
        } else {
            let target = base.checked_sub(id).ok_or("invalid common record pointer")?;
            let (cie, handler, used) = common.get_mut(&target).ok_or("missing common record")?;
            *used = true;
            let initial = word(body, 4)? as i32;
            let range = word(body, 8)?;
            if range > i32::MAX as u32 {
                return Err("invalid range");
            }
            let (handlers, instructions) = match (*handler, body.get(12)) {
                (None, Some(0)) => (None, &body[13..]),
                (Some((indirect, personality)), Some(4)) => {
                    let lsda = except::pointer(address, offset + 17, word(body, 13)?, indirect)?;
                    (Some(Handlers { indirect, personality, lsda }), &body[17..])
                }
                _ => return Err("invalid frame augmentation"),
            };
            let frame = Frame { common: cie, handlers, range, instructions };
            frames.push(Record { offset, cie: target, initial, frame });
        }
        offset = base + size;
    }
    if require_terminator && !terminated {
        return Err("missing terminator");
    }
    if common.values().any(|(_, _, used)| !used) {
        return Err("unreferenced common record");
    }
    Ok(frames)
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
    let mut tables = bald_validate_lsda::Tables::default();
    for Record { offset, cie, mut frame, .. } in records(s.data, false, None)? {
        let r = relocation(offset + 8, 2)?;
        let sym = obj.symbols.get(r.symbol).ok_or("missing symbol")?;
        let code = obj.sections.get(sym.section).ok_or("missing code section")?;
        let delta = u64::try_from(r.addend).map_err(|_| "negative PC offset")?;
        if (sym.bind, sym.kind, sym.value) != (0, 3, 0)
            || code.flags & 6 != 6
            || frame.range == 0
            || delta + u64::from(frame.range) > code.size
        {
            return Err("expected a nonempty range within a local executable section");
        }
        let refs = if let Some(h) = &mut frame.handlers {
            let kind = if h.indirect { 2 } else { 10 };
            let personality = relocation(cie + 19, kind)?;
            let table = relocation(offset + 17, kind)?;
            let index = tables.add(obj, personality, table, h.indirect, frame.range)?;
            h.lsda = u64::try_from(table.addend).map_err(|_| "negative LSDA offset")?;
            Some((personality.symbol, table.symbol, index))
        } else {
            None
        };
        result.push(Source { code: sym.section, delta, frame, refs });
    }
    tables.finish(obj)?;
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
    let mut expected = BTreeMap::new();
    for (file, obj) in objects.iter().enumerate() {
        let bad = |why: &str| Unsupported(format!("input {file} .eh_frame: {why}"));
        for Source { code, delta, mut frame, refs } in sources(obj).map_err(bad)? {
            if let Some(start) = address(file, code) {
                let pc = start.checked_add(delta).ok_or_else(|| bad("address overflow"))?;
                if let (Some((personality, _, index)), Some(h)) = (refs, &mut frame.handlers) {
                    h.personality = symbol(file, personality)?;
                    h.lsda = address(file, index)
                        .and_then(|base| base.checked_add(h.lsda))
                        .ok_or_else(|| Contradiction("missing or overflowing live LSDA".into()))?;
                }
                if expected.insert(pc, frame).is_some() {
                    return Err(bad("duplicate PC"));
                }
            }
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
        for Record { offset, initial, frame, .. } in records(s.data, false, Some(s.addr)).map_err(bad)? {
            let field = offset as u64 + 8;
            let pc = s
                .addr
                .checked_add(field)
                .and_then(|v| v.checked_add_signed(initial.into()))
                .ok_or_else(|| bad("PC overflow"))?;
            if frame.range == 0 || sites.insert(pc, (idx, field)).is_some() {
                return Err(bad("inactive or duplicate initial PC"));
            }
        }
    }
    Ok(sites)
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
        for record in records(output.data, false, Some(output.addr)).map_err(bad)? {
            let at = output.addr.checked_add(record.offset as u64).ok_or_else(|| bad("record overflow"))?;
            let pc = at
                .checked_add(8)
                .and_then(|v| v.checked_add_signed(record.initial.into()))
                .ok_or_else(|| bad("PC overflow"))?;
            if !preceding.remove(&pc) {
                return Err(bad("unexpected record before marker"));
            }
            if preceding.is_empty() {
                let size = word(output.data, record.offset).map_err(bad)?;
                value = at.checked_add(4 + u64::from(size)).ok_or_else(|| bad("record overflow"))?;
                break;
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
    // The classic x86-64 PLT pushes one or two words while resolving.
    // Its synthetic unwind program first tracks PLT0 and then uses the
    // low nibble of RIP to distinguish pushes in each 16-byte stub.
    // Dispatch has independently proved the stubs and their extent.
    if requested && let Some(plt) = image.sections.iter().find(|s| s.name == b".plt") {
        let frame = Frame {
            common: b"\x01zR\0\x01\x78\x10\x01\x1b\x0c\x07\x08\x90\x01\0\0",
            handlers: None,
            range: u32::try_from(plt.size).map_err(|_| Unsupported("oversized PLT".into()))?,
            instructions: b"\x0e\x10\x46\x0e\x18\x4a\x0f\x0b\x77\x08\x80\0\x3f\x1a\x3b\x2a\x33\x24\x22",
        };
        if required.insert(plt.addr, frame).is_some() {
            return Err(Contradiction("PLT overlaps input FDE".into()));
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
    for Record { offset, initial, frame, .. } in records(s.data, replaced || crt_end, Some(s.addr)).map_err(bad)? {
        if replaced && frame.range == 0 {
            continue;
        }
        let record = s.addr.checked_add(offset as u64).ok_or_else(|| bad("record address overflow"))?;
        let pc = record
            .checked_add(8)
            .and_then(|v| v.checked_add_signed(initial.into()))
            .ok_or_else(|| bad("PC overflow"))?;
        let Some(expected) = required.remove(&pc) else {
            return Err(Contradiction(format!(".eh_frame: unexpected or duplicate FDE at PC {pc:#x}")));
        };
        if frame.handlers != expected.handlers {
            return Err(Contradiction(format!(".eh_frame: wrong personality or LSDA at PC {pc:#x}")));
        }
        if frame.common != expected.common
            || frame.range != expected.range
            || if frame.handlers.is_some() {
                frame.instructions != expected.instructions
            } else {
                !same_instructions(frame.instructions, expected.instructions)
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
