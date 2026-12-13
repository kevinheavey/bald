//! Translation checks for the compiler's ordinary x86-64 zR unwind records.
//! Compare instructions as bytes. We check that the linker preserved the
//! compiler's rules. The correctness of the rules themselves is out of scope.
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, Section};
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
    initial: i32,
    frame: Frame<'a>,
}

fn word(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    Ok(u32::from_le_bytes(bytes.get(at..at + 4).ok_or("truncated word")?.try_into().unwrap()))
}

// DWARF32 lengths. Each FDE points backwards from its CIE pointer field
// to the start of a previously decoded CIE, never to a substring of one.
fn records(bytes: &[u8], require_terminator: bool) -> Result<Vec<Record<'_>>, &'static str> {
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
            // Version 1, zR, alignment factors 1 and -8, RIP column 16,
            // one byte of augmentation specifying PC-relative sdata4.
            if !body[4..].starts_with(b"\x01zR\0\x01\x78\x10\x01\x1b") {
                return Err("unsupported common record encoding");
            }
            common.insert(offset, (&body[4..], false));
        } else {
            let target = base.checked_sub(id).ok_or("invalid common record pointer")?;
            let (cie, used) = common.get_mut(&target).ok_or("missing common record")?;
            *used = true;
            let initial = word(body, 4)? as i32;
            let range = word(body, 8)?;
            if range > i32::MAX as u32 || body.get(12) != Some(&0) {
                return Err("invalid range or frame augmentation");
            }
            let frame = Frame { common: cie, range, instructions: &body[13..] };
            frames.push(Record { offset, initial, frame });
        }
        offset = base + size;
    }
    if require_terminator && !terminated {
        return Err("missing terminator");
    }
    if common.values().any(|(_, used)| !used) {
        return Err("unreferenced common record");
    }
    Ok(frames)
}

fn section<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Option<(usize, Section<'a>)>, &'static str> {
    let mut found = elf.sections.iter().copied().enumerate().filter(|(_, s)| s.name == name);
    let Some((index, s)) = found.next() else { return Ok(None) };
    // LLVM emits SHT_X86_64_UNWIND for relocatable .eh_frame.
    let unwind = elf.kind == 1 && name == b".eh_frame" && s.kind == 0x7000_0001;
    if found.next().is_some() || s.kind != 1 && !unwind || s.flags != 2 || s.size != s.data.len() as u64 {
        return Err("duplicate or invalid section");
    }
    Ok(Some((index, s)))
}

fn inputs<'a>(
    objects: &[Elf<'a>],
    address: impl Fn(usize, usize) -> Option<u64>,
) -> Result<BTreeMap<u64, Frame<'a>>, Error> {
    let mut expected = BTreeMap::new();
    for (file, obj) in objects.iter().enumerate() {
        let bad = |why: &str| Unsupported(format!("input {file} .eh_frame: {why}"));
        let Some((idx, s)) = section(obj, b".eh_frame").map_err(bad)? else { continue };
        let mut relas = BTreeMap::new();
        for r in obj.relas.iter().filter(|r| r.section == idx) {
            if r.kind != 2 || relas.insert(r.offset, r).is_some() {
                return Err(bad("expected distinct PC32 relocations"));
            }
        }
        for Record { offset, frame, .. } in records(s.data, false).map_err(bad)? {
            let field = offset as u64 + 8;
            let r = relas.remove(&field).ok_or_else(|| bad("missing PC relocation"))?;
            let sym = obj.symbols.get(r.symbol).ok_or_else(|| bad("missing symbol"))?;
            let code = obj.sections.get(sym.section).ok_or_else(|| bad("missing code section"))?;
            let delta = u64::try_from(r.addend).map_err(|_| bad("negative PC offset"))?;
            if (sym.bind, sym.kind, sym.value) != (0, 3, 0)
                || code.flags & 6 != 6
                || frame.range == 0
                || delta + u64::from(frame.range) > code.size
            {
                return Err(bad("expected a nonempty range within a local executable section"));
            }
            // These relocations describe existing code. They never make it live.
            if let Some(start) = address(file, sym.section) {
                let pc = start.checked_add(delta).ok_or_else(|| bad("address overflow"))?;
                if expected.insert(pc, frame).is_some() {
                    return Err(bad("duplicate PC"));
                }
            }
        }
        if !relas.is_empty() {
            return Err(bad("relocation outside an initial PC"));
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
        for Record { offset, initial, frame } in records(s.data, false).map_err(bad)? {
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
    let mut required = inputs(objects, address)?;
    let bad = |why: &str| Contradiction(format!(".eh_frame: {why}"));
    let bad_header = |why: &str| Contradiction(format!(".eh_frame_hdr: {why}"));
    let table = section(image, b".eh_frame_hdr").map_err(bad_header)?;
    let Some((_, s)) = section(image, b".eh_frame").map_err(bad)? else {
        return if required.is_empty() && table.is_none() { Ok(0) } else { Err(bad("missing section")) };
    };

    let mut index = BTreeMap::new();
    let crt_end = objects.iter().flat_map(|obj| &obj.symbols).any(|s| s.name == b"__FRAME_END__");
    for Record { offset, initial, frame } in records(s.data, replaced || crt_end).map_err(bad)? {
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
        if frame.common != expected.common
            || frame.range != expected.range
            || !same_instructions(frame.instructions, expected.instructions)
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
