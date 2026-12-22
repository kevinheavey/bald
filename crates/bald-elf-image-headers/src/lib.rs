#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use bald_elf_abi::Shdr;
use bald_elf_abi::layout::Layout;
use bald_elf_types::{ELF_MAGIC, ELFCLASS32, ELFCLASS64, ELFDATA2LSB, ELFDATA2MSB, EV_CURRENT};
use bald_file_ranges::Ranges;
pub struct Header {
    pub file_type: u16,
    pub ident: [u8; 16],
    pub machine: u16,
    pub names_index: u16,
}
/// An already-written output's ELF header and section-header table.
pub fn section_table(map: &[u8]) -> Result<(Header, Vec<Shdr>)> {
    section_table_in(map)
}

/// [`section_table`] of an image that need not be in memory.
pub fn section_table_in(image: &(impl Ranges + ?Sized)) -> Result<(Header, Vec<Shdr>)> {
    let head = image.range(0, image.size().min(64)).context("unreadable ELF header")?;
    let ident = head.get(..16).context("patched output has a truncated ELF header")?;
    anyhow::ensure!(ident[..4] == ELF_MAGIC && ident[6] == EV_CURRENT, "patched output has an invalid ELF header");
    let wide = match ident[4] {
        ELFCLASS64 => true,
        ELFCLASS32 => false,
        _ => anyhow::bail!("invalid ELF class"),
    };
    let be = match ident[5] {
        ELFDATA2LSB => false,
        ELFDATA2MSB => true,
        _ => anyhow::bail!("invalid ELF encoding"),
    };
    let value = |bytes: &[u8], at: usize, width: usize| -> Result<u64> {
        let bytes =
            bytes.get(at..at.checked_add(width).context("ELF field overflow")?).context("truncated ELF field")?;
        Ok(if be {
            bytes.iter().fold(0, |v, b| (v << 8) | u64::from(*b))
        } else {
            bytes.iter().rev().fold(0, |v, b| (v << 8) | u64::from(*b))
        })
    };
    let layout = Layout::of(wide);
    let word = layout.word;
    let shoff = usize::try_from(value(&head, layout.e_shoff, word)?)?;
    let entsize = value(&head, layout.e_shentsize, 2)? as usize;
    let count = value(&head, layout.e_shnum, 2)? as usize;
    let shstr = value(&head, layout.e_shstrndx, 2)? as u16;
    anyhow::ensure!(shoff != 0 && entsize == layout.shdr_size, "invalid section header table");
    let section = |header: &[u8]| -> Result<Shdr> {
        let field = |offset, size| value(header, offset, size);
        Ok(Shdr {
            sh_name: field(0, 4)? as u32,
            sh_type: field(4, 4)? as u32,
            sh_flags: field(layout.sh_flags, word)?,
            sh_addr: field(layout.sh_addr, word)?,
            sh_offset: field(layout.sh_offset, word)?,
            sh_size: field(layout.sh_size, word)?,
            sh_link: field(layout.sh_link, 4)? as u32,
            sh_info: field(layout.sh_info, 4)? as u32,
            sh_addralign: field(layout.sh_addralign, word)?,
            sh_entsize: field(layout.sh_entsize, word)?,
        })
    };
    let count = if count == 0 {
        let first = image.range(shoff, entsize).context("truncated section header")?;
        usize::try_from(section(&first)?.sh_size)?
    } else {
        count
    };
    anyhow::ensure!(count > 0 && count <= image.size().saturating_sub(shoff) / entsize, "invalid ELF section count");
    let header = Header {
        file_type: value(&head, 16, 2)? as u16,
        ident: ident.try_into()?,
        machine: value(&head, 18, 2)? as u16,
        names_index: shstr,
    };
    // In pieces: a file's table can hold tens of thousands of sections.
    let mut sections = Vec::with_capacity(count);
    let end = shoff + count * entsize;
    for at in (shoff..end).step_by(1024 * entsize) {
        let rows = image.range(at, (end - at).min(1024 * entsize)).context("truncated section header")?;
        for row in rows.chunks_exact(entsize) {
            sections.push(section(row)?);
        }
    }
    Ok((header, sections))
}

/// The section-name table of an image whose [`section_table`] is `sections`.
pub fn section_names<'a>(
    image: &'a (impl Ranges + ?Sized),
    header: &Header,
    sections: &[Shdr],
) -> Result<std::borrow::Cow<'a, [u8]>> {
    let index = if header.names_index == u16::MAX {
        sections.first().context("missing section table")?.sh_link as usize
    } else {
        header.names_index as usize
    };
    let names = sections.get(index).context("invalid section name index")?;
    anyhow::ensure!(names.sh_type == bald_elf_types::SHT_STRTAB, "invalid section name table");
    image
        .range(usize::try_from(names.sh_offset)?, usize::try_from(names.sh_size)?)
        .context("invalid section name range")
}

/// Whether an ELF object names its own FILE local, which an output keeps in
/// place of a name synthesized from the object's path or member name.
/// `None` when its symbol table is unreadable.
pub fn names_own_file(data: &[u8]) -> Option<bool> {
    names_own_file_in(data)
}

/// [`names_own_file`] of an object that need not be in memory.
pub fn names_own_file_in(object: &(impl Ranges + ?Sized)) -> Option<bool> {
    let (header, sections) = section_table_in(object).ok()?;
    let wide = header.ident[4] == ELFCLASS64;
    let symtab = sections.iter().find(|s| s.sh_type == bald_elf_types::SHT_SYMTAB)?;
    let layout = Layout::of(wide);
    let (width, info) = (layout.sym_size, layout.st_info);
    let start = usize::try_from(symtab.sh_offset).ok()?;
    let locals = usize::try_from(symtab.sh_info).ok()?;
    let end = start.checked_add(locals.checked_mul(width)?)?;
    if end > object.size() {
        return None;
    }
    // The FILE symbol comes first in ordinary objects.
    for at in (start..end).step_by(64 * width) {
        let rows = object.range(at, (end - at).min(64 * width))?;
        if rows.chunks_exact(width).any(|row| row[info] & 0xf == bald_elf_types::STT_FILE) {
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn an_open_file_reads_as_its_bytes_do() {
    let path = std::env::current_exe().unwrap();
    let bytes = std::fs::read(&path).unwrap();
    let file = bald_file_ranges::FileRanges::open(&path).unwrap();
    let ((header, sections), (file_header, file_sections)) =
        (section_table(&bytes).unwrap(), section_table_in(&file).unwrap());
    assert_eq!(sections.len(), file_sections.len());
    let names = section_names(&bytes[..], &header, &sections).unwrap();
    assert_eq!(names, section_names(&file, &file_header, &file_sections).unwrap());
    let symtab = |sections: &[Shdr]| {
        sections
            .iter()
            .position(|s| names[s.sh_name as usize..].starts_with(b".symtab\0"))
            .map(|i| sections[i].sh_offset)
    };
    assert!(symtab(&sections).is_some());
    assert_eq!(symtab(&sections), symtab(&file_sections));
    assert_eq!(names_own_file(&bytes), Some(true));
    assert_eq!(names_own_file_in(&file), Some(true));
}
