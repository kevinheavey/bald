use anyhow::{Context, Result};
use bald_elf_section_table::{WireShdr, parse};
use std::path::Path;

pub(crate) fn write(output: &Path, path: &Path) -> Result<()> {
    let data = std::fs::read(output)?;
    let image = parse(&data)?;
    let f = image.format;
    let e = f.endian;
    let size = if f.is64 { 24 } else { 16 };
    let mut symbols = vec![0; size];
    let mut strings = vec![0];
    if let Some(table) =
        image.shdrs.iter().find(|s| s.sh_type == 2).or_else(|| image.shdrs.iter().find(|s| s.sh_type == 11))
    {
        let names = &image.shdrs[table.sh_link as usize];
        let names = &data[names.sh_offset as usize..(names.sh_offset + names.sh_size) as usize];
        let bytes = &data[table.sh_offset as usize..(table.sh_offset + table.sh_size) as usize];
        for raw in bytes.chunks_exact(size) {
            let info_at = if f.is64 { 4 } else { 12 };
            let index_at = if f.is64 { 6 } else { 14 };
            if raw[info_at] >> 4 == 0 || e.read16(raw, index_at) == Some(0) {
                continue;
            }
            let name_at = e.read32(raw, 0).context("invalid import symbol")? as usize;
            let name = names.get(name_at..).context("invalid import name")?;
            let len = name.iter().position(|&b| b == 0).context("unterminated import name")?;
            let mut sym = raw.to_vec();
            sym[..4].copy_from_slice(&e.bytes32(strings.len() as u32));
            sym[index_at..index_at + 2].copy_from_slice(&e.bytes16(0xfff1));
            strings.extend_from_slice(&name[..=len]);
            symbols.extend_from_slice(&sym);
        }
    }
    let mut out = image.ehdr;
    // GNU writes an executable's import library as ET_REL, and no entry.
    if e.read16(&out, 16) == Some(2) {
        out[16..18].copy_from_slice(&e.bytes16(1));
    }
    out[24..24 + f.word_size()].fill(0);
    // No loadable segments: only absolute symbol definitions.
    let phoff = if f.is64 { 32 } else { 28 };
    out[phoff..phoff + f.word_size()].fill(0);
    out[f.layout().e_phnum..f.layout().e_phnum + 2].fill(0);
    let symoff = out.len();
    out.extend_from_slice(&symbols);
    let stroff = out.len();
    out.extend_from_slice(&strings);
    let nameoff = out.len();
    let names = b"\0.symtab\0.strtab\0.shstrtab\0";
    out.extend_from_slice(names);
    while out.len() % f.word_size() != 0 {
        out.push(0);
    }
    let shoff = out.len();
    WireShdr::default().append(f, &mut out)?;
    WireShdr {
        name: 1,
        sh_type: 2,
        offset: symoff as u64,
        size: symbols.len() as u64,
        link: 2,
        info: 1,
        align: f.word_size() as u64,
        entsize: size as u64,
        ..WireShdr::default()
    }
    .append(f, &mut out)?;
    for (name, offset, len) in [(9, stroff, strings.len()), (17, nameoff, names.len())] {
        WireShdr { name, sh_type: 3, offset: offset as u64, size: len as u64, align: 1, ..WireShdr::default() }
            .append(f, &mut out)?;
    }
    f.patch_header(&mut out, shoff as u64, 4, 3)?;
    std::fs::write(path, out)?;
    Ok(())
}
