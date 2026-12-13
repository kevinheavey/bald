//! Spare PT_LOADs in a hosted incremental PIE. Derive their bounds from
//! ordinary sections and the adjacent file and memory ranges. Never use
//! the linker's cache to explain extra writable or executable space.
use crate::{Contradiction, Elf, Error, LOAD, PAGE, Section, Segment, Unsupported, end};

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

fn capacities(elf: &Elf<'_>) -> Result<[u64; 3], Error> {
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
pub(super) fn spare(elf: &Elf<'_>, p: &Segment, s: &Section<'_>, image: &[u8]) -> Result<(), Error> {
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
    let sizes = capacities(elf)?;
    let skip = sizes[..index].iter().copied().try_fold(0, end)?;
    let rest = sizes[index..].iter().copied().try_fold(0, end)?;
    let base = end(page(end(last.vaddr, last.memsz)?)?, PAGE)?;
    if [code, ro, data][index].vaddr != p.vaddr
        || p.align != PAGE
        || !p.offset.is_multiple_of(PAGE)
        || p.vaddr != end(base, skip)?
        || end(p.offset, rest)? != symtab.offset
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
    let start = end(p.offset, s.size)?;
    let limit = end(p.offset, p.filesz)?;
    if image.get(start as usize..limit as usize).is_none_or(|bytes| bytes.iter().any(|&v| v != 0)) {
        return Err(Contradiction(format!("unexplained bytes after {}", String::from_utf8_lossy(s.name))));
    }
    Ok(())
}

/// A re-placement may append unwind records while keeping the following
/// exception table fixed. Infer the initial frame size from that boundary
/// and the cold profile's doubled size plus 256 KiB. The caller still
/// checks every unused byte is zero and validates both file positions.
pub(super) fn frame_padding(elf: &Elf<'_>, s: &Section<'_>) -> Result<u64, Error> {
    let next = required(elf, b".gcc_except_table")?;
    let capacity = next.offset.checked_sub(s.offset).ok_or("reversed hosted unwind tables")?;
    let doubled = capacity.checked_sub(0x4_0000).ok_or("missing hosted unwind reserve")?;
    if doubled == 0
        || !doubled.is_multiple_of(8)
        || next.addr != end(s.addr, capacity)?
        || (next.kind, next.flags, next.align) != (1, 2, 4)
        || (s.kind, s.flags, s.align) != (1, 2, 8)
        || !s.size.is_multiple_of(4)
        || s.size < doubled / 2
        || s.size > capacity
    {
        return Err("invalid hosted unwind capacity".into());
    }
    Ok(capacity - s.size)
}

#[cfg(test)]
mod tests {
    use super::{capacities, frame_padding, spare};
    use crate::{Elf, LOAD, Section, Segment};

    fn section(name: &'static [u8], offset: u64, size: u64) -> Section<'static> {
        Section {
            name,
            kind: 1,
            flags: 2,
            addr: offset,
            offset,
            size,
            align: 8,
            entsize: 0,
            link: 0,
            info: 0,
            data: &[],
        }
    }

    fn image(sections: Vec<Section<'static>>) -> Elf<'static> {
        Elf { kind: 3, entry: 0, phoff: 64, sections, segments: vec![], symbols: vec![], relas: vec![] }
    }

    #[test]
    fn small_and_scaled_reserves_include_written_and_read_only_data() {
        let mut elf = image(vec![section(b".text", 0, 0x1000)]);
        assert_eq!(capacities(&elf).unwrap(), [0x200000, 0x100000, 0x40000]);
        elf.sections[0].size = 0x9c16497;
        elf.sections.extend([
            section(b".rodata", 0, 0x61be70),
            section(b".gcc_except_table", 0, 0x488658),
            section(b".data", 0, 0x4cc8),
            section(b".data.rel.ro", 0, 0x3cfbb8),
            section(b".bss", 0, 0x5f28),
        ]);
        assert_eq!(capacities(&elf).unwrap(), [0x4e0c000, 0x2aa000, 0xf7000]);
        elf.sections.push(section(b".dynstr", 0, 0x100000));
        assert_eq!(capacities(&elf).unwrap()[1], 0x4ca000);
        elf.sections.push(section(b".dynsym", 0, u64::MAX));
        assert!(capacities(&elf).is_err());
    }

    #[test]
    fn appended_frames_must_fit_the_original_room() {
        let lsda = Section { align: 4, ..section(b".gcc_except_table", 0x42080, 8) };
        let elf = image(vec![lsda]);
        let frame = section(b".eh_frame", 0x2000, 0x60);
        assert_eq!(frame_padding(&elf, &frame).unwrap(), 0x40020);
        for size in [0x3c, 0x41, 0x40084] {
            assert!(frame_padding(&elf, &Section { size, ..frame }).is_err());
        }
        let shifted = image(vec![Section { addr: lsda.addr + 4, ..lsda }]);
        assert!(frame_padding(&shifted, &frame).is_err());
    }

    #[test]
    fn patch_loads_have_exact_permissions_positions_sizes_and_zero_tails() {
        let mut elf = image(vec![
            section(b".text", 0, 0x1000),
            section(b".strtab", 0x1000, 0x100),
            section(b".symtab", 0x344000, 0x100),
        ]);
        let load = |offset, vaddr, flags, filesz| Segment {
            kind: LOAD,
            offset,
            vaddr,
            flags,
            filesz,
            memsz: filesz,
            align: 4096,
        };
        elf.segments = vec![
            load(0, 0, 6, 0x1000),
            load(0x4000, 0x2000, 5, 0x200000),
            load(0x204000, 0x202000, 4, 0x100000),
            load(0x304000, 0x302000, 6, 0x40000),
        ];
        let mut raw = vec![0; 0x344000];
        for (index, name, size, flags, align) in
            [(1, b".bald.text".as_slice(), 0, 6, 16), (2, b".bald.rodata", 17, 2, 16), (3, b".bald.data", 1, 3, 8)]
        {
            let p = elf.segments[index];
            let s = Section { flags, addr: p.vaddr, align, ..section(name, p.offset, size) };
            spare(&elf, &p, &s, &raw).unwrap();
            for wrong in [
                Segment { memsz: p.filesz + 1, ..p },
                Segment { filesz: p.filesz + 4096, memsz: p.memsz + 4096, ..p },
                Segment { flags: 7, ..p },
                Segment { offset: p.offset + 4096, ..p },
                Segment { vaddr: p.vaddr + 4096, ..p },
            ] {
                assert!(spare(&elf, &wrong, &s, &raw).is_err());
            }
            for at in [p.offset + s.size, p.offset + p.filesz - 1] {
                raw[at as usize] = 1;
                assert!(spare(&elf, &p, &s, &raw).is_err());
                raw[at as usize] = 0;
            }
        }
    }
}
