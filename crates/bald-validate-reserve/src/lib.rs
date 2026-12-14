//! Spare PT_LOADs in a hosted incremental PIE. Derive their bounds from
//! ordinary sections and the adjacent file and memory ranges. Never use
//! the linker's cache to explain extra writable or executable space.
#![forbid(unsafe_code)]
use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Section, Segment};

pub mod tables;
pub mod tls;

const PAGE: u64 = 4096;
const LOAD: u32 = 1;

fn end(start: u64, size: u64) -> Result<u64, Error> {
    start.checked_add(size).ok_or("hosted extent overflow".into())
}

fn page(value: u64) -> Result<u64, Error> {
    value.checked_next_multiple_of(PAGE).ok_or("hosted spare page overflow".into())
}

fn unique<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Option<Section<'a>>, Error> {
    let mut matched = elf.sections.iter().filter(|s| s.name == name);
    let first = matched.next().copied();
    if matched.next().is_some() {
        return Err(Contradiction(format!("duplicate {}", String::from_utf8_lossy(name))));
    }
    Ok(first)
}

fn required<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Section<'a>, Error> {
    unique(elf, name)?.ok_or_else(|| Unsupported(format!("hosted spare needs {}", String::from_utf8_lossy(name))))
}

/// Text, read-only and writable spare load sizes for a hosted incremental link.
pub fn capacities(elf: &Elf<'_>) -> Result<[u64; 3], Error> {
    let size = |name: &[u8]| Ok::<_, Error>(unique(elf, name)?.map_or(0, |s| s.size));
    let code = required(elf, b".text")?.size;
    let constants = end(size(b".rodata")?, size(b".gcc_except_table")?)?;
    let writable = end(size(b".data")?, end(size(b".data.rel.ro")?, size(b".bss")?)?)?;

    // Each nonempty dynamic table may need twice its current size and
    // 128 KiB. Only a table set that cannot fit in half the constants
    // reserve is entitled to a separate allowance.
    let mut tables = 0;
    for name in [b".dynsym".as_slice(), b".dynstr", b".gnu.hash", b".gnu.version", b".gnu.version_r"] {
        let bytes = size(name)?;
        if bytes != 0 {
            tables = end(tables, end(end(bytes, bytes)?, 0x2_0000)?)?;
        }
    }
    let mut read = (constants / 4).max(0x10_0000);
    if tables > read / 2 {
        read = end(read, tables)?;
    }
    Ok([page((code / 2).max(0x20_0000))?, page(read)?, page((writable / 4).max(0x4_0000))?])
}

/// The caller checks all PT_LOADs are ordered and disjoint, and the three
/// spare names occur in order, one per load. Here require those loads to be
/// last, consecutive in both spaces, one page above the ordinary image and
/// immediately before the relocated symbol table.
pub fn spare(
    elf: &Elf<'_>,
    p: &Segment,
    s: &Section<'_>,
    image: &[u8],
    extra: &[&Section<'_>],
    moved: Option<&tables::Initial>,
) -> Result<(), Error> {
    let (index, permissions, flags, alignment) = match s.name {
        b".bald.text" => (0, 5, 6, 16),
        b".bald.rodata" => (1, 4, 2, 16),
        b".bald.data" => (2, 6, 3, 8),
        _ => return Err(Unsupported("unknown hosted spare".into())),
    };
    let loads: Vec<_> = elf.segments.iter().filter(|p| p.kind == LOAD).collect();
    let [.., last, code, ro, data] = loads.as_slice() else {
        return Err("missing hosted spare loads".into());
    };
    let symtab = required(elf, b".symtab")?;
    let strings = required(elf, b".strtab")?;
    let symbol_base = if let Some(old) = moved { old.symbol_base(&symtab)? } else { symtab.offset };
    let sizes = if let Some(old) = moved { old.capacities } else { capacities(elf)? };
    let skip = sizes[..index].iter().copied().try_fold(0, end)?;
    let rest = sizes[index..].iter().copied().try_fold(0, end)?;
    let base = end(page(end(last.vaddr, last.memsz)?)?, PAGE)?;
    if [code, ro, data][index].vaddr != p.vaddr
        || p.align != PAGE
        || !p.offset.is_multiple_of(PAGE)
        || p.vaddr != end(base, skip)?
        || end(p.offset, rest)? != symbol_base
        || end(strings.offset, strings.size)? > code.offset
        || p.flags != permissions
        || p.filesz != sizes[index]
        || p.memsz != p.filesz
        || s.size > p.filesz
        || (s.addr, s.offset) != (p.vaddr, p.offset)
        || (s.kind, s.flags, s.align) != (1, flags, alignment)
        || (s.link, s.info, s.entsize) != (0, 0, 0)
    {
        return Err("invalid hosted re-placement segment".into());
    }
    if index == 1
        && let Some(initial) = moved
    {
        return tables::extensions(initial, p, s, image, extra);
    }
    if !extra.is_empty() {
        return Err("unexplained hosted spare sections".into());
    }
    let start = end(p.offset, s.size)?;
    let limit = end(p.offset, p.filesz)?;
    if image.get(start as usize..limit as usize).is_none_or(|bytes| bytes.iter().any(|&v| v != 0)) {
        return Err(Contradiction(format!("unexplained bytes after {}", String::from_utf8_lossy(s.name))));
    }
    Ok(())
}

/// Derive the cold frame extent and remaining space together. Re-placement
/// may append records while keeping the following exception table or CRT
/// ABI note fixed. The original slot has twice the cold size plus 256 KiB.
fn frame_extent(elf: &Elf<'_>, s: &Section<'_>) -> Result<(u64, u64), Error> {
    let next = if let Some(table) = unique(elf, b".gcc_except_table")? {
        Some((table, 1))
    } else if let Some(note) = unique(elf, b".note.ABI-tag")? {
        if note.size != 32 {
            return Err("invalid ABI note after hosted unwind table".into());
        }
        Some((note, 7))
    } else {
        None
    };
    let (offset, addr) = if let Some((next, kind)) = next {
        if (next.kind, next.flags, next.align) != (kind, 2, 4) {
            return Err("invalid section after hosted unwind table".into());
        }
        (next.offset, next.addr)
    } else {
        // A shared library without exception tables or the executable's
        // CRT note can end its read-only load with the frame reservation.
        let mut loads = elf
            .segments
            .iter()
            .filter(|p| p.kind == LOAD && s.offset.checked_sub(p.offset).is_some_and(|d| d < p.filesz));
        let Some(p) = loads.next() else { return Err("unmapped hosted unwind table".into()) };
        if elf.kind != 3 || elf.entry != 0 || loads.next().is_some() || p.flags != 4 || p.filesz != p.memsz {
            return Err("invalid final hosted unwind mapping".into());
        }
        (end(p.offset, p.filesz)?, end(p.vaddr, p.memsz)?)
    };
    let capacity = offset.checked_sub(s.offset).ok_or("reversed hosted unwind tables")?;
    let doubled = capacity.checked_sub(0x4_0000).ok_or("missing hosted unwind reserve")?;
    if doubled == 0
        || !doubled.is_multiple_of(8)
        || addr != end(s.addr, capacity)?
        || (s.kind, s.flags, s.align) != (1, 2, 8)
        || !s.size.is_multiple_of(4)
        || s.size < doubled / 2
        || s.size > capacity
    {
        return Err("invalid hosted unwind capacity".into());
    }
    Ok((doubled / 2, capacity - s.size))
}

/// Size before the original terminator was overwritten by new records.
pub fn initial_frame_size(elf: &Elf<'_>, frame: &Section<'_>) -> Result<u64, Error> {
    frame_extent(elf, frame).map(|(initial, _)| initial)
}

/// Remaining space after appended records. The caller checks all padding bytes.
pub fn frame_padding(elf: &Elf<'_>, frame: &Section<'_>) -> Result<u64, Error> {
    frame_extent(elf, frame).map(|(_, padding)| padding)
}
