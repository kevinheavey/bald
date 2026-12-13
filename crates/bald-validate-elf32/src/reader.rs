//! Fixed-width little-endian ELF32 reader. Widen record fields only after
//! checking 32-bit extents. REL addends stay in the input section bytes.
use bald_validate_elf::ReadError::{Malformed, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Section, Segment, Symbol};
use object::LittleEndian as Le;
use object::elf;
use object::read::elf::{FileHeader, ProgramHeader, SectionHeader};

fn extent(start: u32, len: u32) -> bool {
    u64::from(start) + u64::from(len) <= 1u64 << 32
}

fn name(table: &[u8], offset: u32) -> Result<&[u8], Error> {
    let tail = table.get(offset as usize..).ok_or("offset outside string table")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated name")?;
    Ok(&tail[..end])
}

fn strings<'a>(table: &[elf::SectionHeader32<Le>], index: usize, data: &'a [u8]) -> Result<&'a [u8], Error> {
    let h = table.get(index).filter(|s| s.sh_type(Le) == elf::SHT_STRTAB).ok_or("missing string table")?;
    let names = h.data(Le, data).map_err(|e| e.to_string())?;
    if names.first() != Some(&0) || names.last() != Some(&0) {
        return Err("missing string sentinel".into());
    }
    Ok(names)
}

fn symbols<'a>(
    table: &Section<'a>,
    headers: &[elf::SectionHeader32<Le>],
    data: &'a [u8],
) -> Result<Vec<Symbol<'a>>, Error> {
    let names = strings(headers, table.link, data)?;
    let rows = object::pod::slice_from_all_bytes::<elf::Sym32<Le>>(table.data).map_err(|_| "partial ELF32 symbol")?;
    if table.info == 0 || table.info > rows.len() || table.data.get(..16) != Some(&[0; 16]) {
        return Err("bad ELF32 symbol prefix".into());
    }
    let mut result = Vec::with_capacity(rows.len());
    for (i, r) in rows.iter().enumerate() {
        let section = r.st_shndx.get(Le);
        if r.st_other != 0 || section == elf::SHN_XINDEX {
            return Err(Unsupported(format!("metadata on symbol {i}")));
        }
        if (section != elf::SHN_ABS && usize::from(section) >= headers.len()) || (i < table.info) != (r.st_bind() == 0)
        {
            return Err(Malformed(format!("invalid ELF32 symbol {i}")));
        }
        result.push(Symbol {
            name: name(names, r.st_name.get(Le))?,
            bind: r.st_bind(),
            kind: r.st_type(),
            vis: 0,
            section: usize::from(section),
            value: r.st_value.get(Le).into(),
            size: r.st_size.get(Le).into(),
        });
    }
    Ok(result)
}

fn segments(header: &elf::FileHeader32<Le>, data: &[u8]) -> Result<Vec<Segment>, Error> {
    let rows = header.program_headers(Le, data).map_err(|e| e.to_string())?;
    let mut result = Vec::with_capacity(rows.len());
    for h in rows {
        if !extent(h.p_vaddr(Le), h.p_memsz(Le))
            || !extent(h.p_offset(Le), h.p_filesz(Le))
            || h.data(Le, data).is_err()
            || h.p_filesz(Le) > h.p_memsz(Le)
            || h.p_align(Le) > 1 && !h.p_align(Le).is_power_of_two()
            || h.p_offset(Le) % h.p_align(Le).max(1) != h.p_vaddr(Le) % h.p_align(Le).max(1)
        {
            return Err("invalid ELF32 segment geometry".into());
        }
        result.push(Segment {
            kind: h.p_type(Le),
            flags: h.p_flags(Le),
            offset: h.p_offset(Le).into(),
            vaddr: h.p_vaddr(Le).into(),
            filesz: h.p_filesz(Le).into(),
            memsz: h.p_memsz(Le).into(),
            align: h.p_align(Le).into(),
        });
    }
    Ok(result)
}

pub(super) fn read(data: &[u8], object: bool, arm: bool) -> Result<Elf<'_>, Error> {
    let h = elf::FileHeader32::<Le>::parse(data).map_err(|e| e.to_string())?;
    let (machine, flags) = if arm {
        (elf::EM_ARM, elf::EF_ARM_EABI_VER5 | if object { 0 } else { elf::EF_ARM_ABI_FLOAT_SOFT })
    } else {
        (elf::EM_386, 0)
    };
    if !h.is_little_endian()
        || h.e_machine(Le) != machine
        || h.e_flags(Le) != flags
        || data[7..9] != [0; 2]
        || h.e_type(Le) != if object { elf::ET_REL } else { elf::ET_EXEC }
    {
        return Err(Unsupported("unexpected static ELF32 target, flags or type".into()));
    }
    let count = h.e_shnum(Le);
    let shoff = h.e_shoff(Le);
    let phoff = h.e_phoff(Le);
    if h.e_version(Le) != 1
        || h.e_ehsize(Le) != 52
        || count == 0
        || count >= elf::SHN_LORESERVE
        || h.e_shstrndx(Le) >= count
        || shoff < 52
        || h.e_shentsize(Le) != 40
        || !extent(shoff, u32::from(count) * 40)
        || h.e_phnum(Le) == elf::PN_XNUM
        || if object {
            phoff != 0 || h.e_phnum(Le) != 0 || h.e_entry(Le) != 0
        } else {
            phoff != 52 || h.e_phnum(Le) == 0 || h.e_phentsize(Le) != 32
        }
    {
        return Err("invalid ELF32 header geometry".into());
    }
    let segments = segments(h, data)?;
    let headers = h.section_headers(Le, data).map_err(|e| e.to_string())?;
    if object::pod::bytes_of(&headers[0]) != [0; 40] {
        return Err("invalid ELF32 null section".into());
    }
    let names = strings(headers, h.e_shstrndx(Le) as usize, data)?;
    let mut ranges = vec![(0u64, 52 + 32 * segments.len() as u64), (u64::from(shoff), 40 * headers.len() as u64)];
    let mut sections = Vec::with_capacity(headers.len());
    let mut symtab = None;
    for (index, r) in headers.iter().enumerate() {
        if !extent(r.sh_addr(Le), r.sh_size(Le))
            || r.sh_type(Le) != elf::SHT_NOBITS && !extent(r.sh_offset(Le), r.sh_size(Le))
            || r.sh_link(Le) >= u32::from(count)
            || r.sh_addralign(Le) > 1 && !r.sh_addralign(Le).is_power_of_two()
            || (object || r.sh_flags(Le) & 2 == 0) && r.sh_addr(Le) != 0
        {
            return Err(Malformed(format!("invalid ELF32 section {index} geometry")));
        }
        let bytes = r.data(Le, data).map_err(|e| e.to_string())?;
        if !bytes.is_empty() {
            ranges.push((r.sh_offset(Le).into(), bytes.len() as u64));
        }
        if r.sh_type(Le) == elf::SHT_SYMTAB && (r.sh_entsize(Le) != 16 || symtab.replace(index).is_some()) {
            return Err("invalid ELF32 symbol table".into());
        }
        sections.push(Section {
            name: name(names, r.sh_name(Le))?,
            kind: r.sh_type(Le),
            flags: r.sh_flags(Le).into(),
            addr: r.sh_addr(Le).into(),
            offset: r.sh_offset(Le).into(),
            size: r.sh_size(Le).into(),
            align: r.sh_addralign(Le).into(),
            entsize: r.sh_entsize(Le).into(),
            link: r.sh_link(Le) as usize,
            info: r.sh_info(Le) as usize,
            data: bytes,
        });
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|p| p[0].0 + p[0].1 > p[1].0) {
        return Err("overlapping ELF32 file extents".into());
    }
    let symbols = symbols(&sections[symtab.ok_or("missing ELF32 symbol table")?], headers, data)?;
    Ok(Elf {
        kind: h.e_type(Le),
        entry: h.e_entry(Le).into(),
        phoff: phoff.into(),
        sections,
        segments,
        symbols,
        relas: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn exclusive_end_may_equal_but_never_exceed_4gib() {
        assert!(super::extent(0xffff_fff0, 16));
        assert!(!super::extent(0xffff_fff0, 17));
    }
}
