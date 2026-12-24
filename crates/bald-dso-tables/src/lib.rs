//! The tables of a shared library: headers, dynamic symbols, string tables and versions.
use anyhow::{Context, Result};
use bald_elf_abi::{Ehdr, Shdr, Sym, Verdaux, Verdef, Vernaux, Verneed, valid_section_header_entsize};
use bald_elf_string_table::{c_str, validate_elf_string_table};
use bald_elf_types::{
    Arch, ELF_MAGIC, ELFCLASS64, ELFDATA2LSB, ET_DYN, SHT_GNU_HASH, SHT_GNU_VERDEF, SHT_GNU_VERNEED, SHT_GNU_VERSYM,
    SHT_STRTAB, VERSYM_HIDDEN,
};
use bald_error::implementation::{integer_context_message, message as msg, missing, missing_message};

#[cold]
fn unsupported_machine(name: &str, machine: u16) -> anyhow::Error {
    bald_error::unsupported(format!(
        "{name}: shared object has unsupported machine {machine} (bald links {})",
        bald_elf_types::Arch::SUPPORTED_MACHINES
    ))
}
/// The ELF header and the section headers of a shared library that Bald can link.
pub fn headers<'a>(name: &str, data: &'a [u8]) -> Result<(&'a Ehdr, &'a [Shdr])> {
    let ehdr: &Ehdr = &cast_slice(data, 0, 1, "ELF header")?[0];
    if ehdr.e_ident[..4] != ELF_MAGIC {
        return Err(msg(format!("{name}: not an ELF file")));
    }
    if ehdr.e_ident[4] != ELFCLASS64 || ehdr.e_ident[5] != ELFDATA2LSB {
        return Err(msg(format!("{name}: only 64-bit little-endian ELF shared objects are supported")));
    }
    if ehdr.e_type != ET_DYN {
        let e_type = ehdr.e_type;
        return Err(msg(format!("{name}: not a shared object (e_type={e_type})")));
    }
    if Arch::from_machine(ehdr.e_machine).is_none() {
        let machine = ehdr.e_machine;
        return Err(unsupported_machine(name, machine));
    }
    if !valid_section_header_entsize(ehdr.e_shoff, ehdr.e_shentsize) {
        let size = ehdr.e_shentsize;
        return Err(msg(format!(
            "{name}: invalid ELF64 section header entry size {size} (expected {})",
            std::mem::size_of::<Shdr>()
        )));
    }
    // Extended section counts live in section header zero.
    let shnum = if ehdr.e_shnum == 0 && ehdr.e_shoff != 0 {
        let first: &[Shdr] = cast_slice(data, ehdr.e_shoff, 1, "section header 0")
            .with_context(|| format!("{name}: bad section header 0"))?;
        first[0].sh_size as usize
    } else {
        ehdr.e_shnum as usize
    };
    let sections: &'a [Shdr] = cast_slice(data, ehdr.e_shoff, shnum, "section headers")
        .with_context(|| format!("{name}: bad section headers"))?;
    Ok((ehdr, sections))
}

/// A dynamic symbol table, its names and its hash table.
pub struct Tables<'a> {
    pub syms: &'a [Sym],
    pub strtab: &'a [u8],
    /// Only a table that is worth using.
    pub hash: Option<bald_dso_gnu_hash::GnuHash<'a>>,
}

/// The symbol table `shdr`. `versions` is the number of entries of `.gnu.version`, if there is one.
pub fn dynsym<'a>(
    name: &str,
    data: &'a [u8],
    ehdr: &Ehdr,
    sections: &[Shdr],
    shdr: &Shdr,
    versions: Option<usize>,
    lld: bool,
) -> Result<Tables<'a>> {
    let entry_size = std::mem::size_of::<Sym>() as u64;
    if shdr.sh_entsize != entry_size {
        let size = shdr.sh_entsize;
        return Err(msg(format!("{name}: invalid dynsym entry size {size} (expected {})", std::mem::size_of::<Sym>())));
    }
    if !shdr.sh_size.is_multiple_of(entry_size) {
        return Err(msg(format!("{name}: dynsym contains a partial entry")));
    }
    let count = usize::try_from(shdr.sh_size / entry_size)
        .map_err(|error| integer_context_message(error, format!("{name}: dynsym has too many entries")))?;
    if versions.is_some_and(|n| n != count) {
        return Err(msg(format!("{name}: versym count does not match dynsym")));
    }
    // LLD also refuses 0: the null entry is always local.
    if shdr.sh_info as usize > count || lld && shdr.sh_info == 0 {
        let first_global = shdr.sh_info;
        return Err(msg(format!("{name}: invalid dynsym sh_info {first_global} for {count} symbols")));
    }
    let syms: &[Sym] =
        cast_slice(data, shdr.sh_offset, count, "dynsym").with_context(|| format!("{name}: bad dynsym"))?;
    let strtab = linked_strtab(data, sections, shdr, (name, "dynsym", "dynstr"))?;
    let strtab = validate_elf_string_table(name, strtab, ".dynstr")?;
    let hash = (sections.iter().find(|s| s.sh_type == SHT_GNU_HASH))
        .and_then(|h| cast_slice::<u8>(data, h.sh_offset, usize::try_from(h.sh_size).ok()?, "").ok())
        .and_then(|bytes| {
            let elf32 = ehdr.e_ident[bald_elf_types::EI_WIDENED_ELF32] == bald_elf_types::ELFCLASS32;
            bald_dso_gnu_hash::GnuHash::parse(bytes, count, elf32)
        })
        .filter(|hash| !hash.crowded());
    Ok(Tables { syms, strtab, hash })
}

/// `count` records at the offset `off`. `what` names them in errors.
pub fn cast_slice<'link, T: bytemuck::Pod>(
    data: &'link [u8],
    off: u64,
    count: usize,
    what: &str,
) -> Result<&'link [T]> {
    let start = off as usize;
    let len = count.checked_mul(std::mem::size_of::<T>()).ok_or_else(|| missing("size overflow"))?;
    let end = start.checked_add(len).ok_or_else(|| missing("overflow"))?;
    if end > data.len() {
        return Err(msg(format!("{what} out of bounds")));
    }
    bytemuck::try_cast_slice(&data[start..end]).map_err(|e| msg(format!("{what}: bad cast: {e}")))
}

/// A version an undefined reference asks for, and the library its `.gnu.version_r` entry names (`vn_file`). Both
/// are empty for LLD if the index has no entry but a larger one has: it refuses only an index past them all.
#[derive(Clone, Copy, Default)]
pub struct NeededVersion<'link> {
    pub name: &'link [u8],
    pub file: &'link [u8],
}
/// The entries of `.gnu.version`.
pub fn parse_versym<'link>(name: &str, data: &'link [u8], sections: &'link [Shdr]) -> Result<Option<&'link [u16]>> {
    let Some(hdr) = sections.iter().find(|s| s.sh_type == SHT_GNU_VERSYM) else {
        return Ok(None);
    };
    if hdr.sh_entsize != std::mem::size_of::<u16>() as u64 {
        let size = hdr.sh_entsize;
        return Err(msg(format!("{name}: invalid versym entry size {size} (expected {})", std::mem::size_of::<u16>())));
    }
    if !hdr.sh_size.is_multiple_of(2) {
        return Err(msg(format!("{name}: versym contains a partial entry")));
    }
    let count = usize::try_from(hdr.sh_size / std::mem::size_of::<u16>() as u64)
        .map_err(|error| integer_context_message(error, format!("{name}: versym has too many entries")))?;
    let entries = cast_slice(data, hdr.sh_offset, count, "versym").with_context(|| format!("{name}: bad versym"))?;
    Ok(Some(entries))
}
/// Values by version index, up to the largest index that has one.
pub type Versions<T> = Vec<Option<T>>;
fn put_version<T: Copy>(versions: &mut Versions<T>, index: u16, value: T) {
    let index = usize::from(index);
    if index >= versions.len() {
        versions.resize(index + 1, None);
    }
    versions[index] = Some(value);
}
/// The version index and name of the definition at `pos`, and the place of the next one, if there is one.
///
/// Every non-terminal vd_next must reach another complete record before `end`, the end of
/// the section. Otherwise a corrupt graph could silently stop after the
/// definitions parsed before an out-of-section edge.
fn verdef_at<'link>(
    name: &str,
    data: &'link [u8],
    strtab: &'link [u8],
    (pos, end): (usize, usize),
) -> Result<(u16, &'link [u8], Option<usize>)> {
    let vd: &Verdef = &cast_slice(data, pos as u64, 1, "verdef")?[0];
    if vd.vd_version != 1 || vd.vd_cnt == 0 || vd.vd_aux < std::mem::size_of::<Verdef>() as u32 {
        return Err(msg(format!("{name}: invalid version definition header")));
    }
    let aux_off = pos
        .checked_add(vd.vd_aux as usize)
        .ok_or_else(|| missing_message(format!("{name}: verdef vd_aux overflows")))?;
    if aux_off.checked_add(std::mem::size_of::<Verdaux>()).is_none_or(|aux_end| aux_end > end) {
        let offset = vd.vd_aux;
        return Err(msg(format!("{name}: verdef vd_aux offset {offset} leaves its section")));
    }
    let aux: &Verdaux = &cast_slice(data, aux_off as u64, 1, "verdaux")?[0];
    let version_index = vd.vd_ndx;
    let name_offset = aux.vda_name;
    let version_name = c_str(strtab, name_offset as u64).ok_or_else(|| {
        missing_message(format!("{name}: verdef name offset {name_offset} is outside its string table"))
    })?;
    if vd.vd_next == 0 {
        return Ok((version_index, version_name, None));
    }
    let next = pos
        .checked_add(vd.vd_next as usize)
        .ok_or_else(|| missing_message(format!("{name}: verdef vd_next overflows")))?;
    if next.checked_add(std::mem::size_of::<Verdef>()).is_none_or(|next_end| next_end > end) {
        let offset = vd.vd_next;
        return Err(msg(format!("{name}: verdef vd_next offset {offset} leaves its section")));
    }
    Ok((version_index, version_name, Some(next)))
}
/// Parse a DSO's .gnu.version_d into the version name of each version index. The first Verdaux of each Verdef holds the name; index 1 is the
/// library's own base version (treated as unversioned).
pub fn parse_verdef<'link>(name: &str, data: &'link [u8], sections: &'link [Shdr]) -> Result<Versions<&'link [u8]>> {
    let mut names = Vec::new();
    let Some(vd_hdr) = sections.iter().find(|s| s.sh_type == SHT_GNU_VERDEF) else {
        return Ok(names);
    };
    let strtab_hdr = sections
        .get(vd_hdr.sh_link as usize)
        .ok_or_else(|| missing_message(format!("{name}: bad verdef strtab link")))?;
    if strtab_hdr.sh_type != SHT_STRTAB {
        return Err(msg(format!("{name}: verdef link is not a string table")));
    }
    let vstart = strtab_hdr.sh_offset as usize;
    let strtab = vstart
        .checked_add(strtab_hdr.sh_size as usize)
        .and_then(|e| data.get(vstart..e))
        .ok_or_else(|| missing_message(format!("{name}: verdef strtab out of range")))?;
    let strtab = validate_elf_string_table(name, strtab, "verdef string table")?;
    let base = vd_hdr.sh_offset as usize;
    let end = base
        .checked_add(vd_hdr.sh_size as usize)
        .filter(|&e| e <= data.len())
        .ok_or_else(|| missing_message(format!("{name}: verdef section out of range")))?;
    if (vd_hdr.sh_size != 0) & (vd_hdr.sh_size < std::mem::size_of::<Verdef>() as u64) {
        return Err(msg(format!("{name}: truncated version definition")));
    }
    let mut pos = base;
    while pos + std::mem::size_of::<Verdef>() <= end {
        let (index, version, next) = verdef_at(name, data, strtab, (pos, end))?;
        put_version(&mut names, index, version);
        let Some(next) = next else { break };
        pos = next;
    }
    Ok(names)
}
fn put_need<'link>(
    names: &mut Versions<NeededVersion<'link>>,
    strtab: &'link [u8],
    verneed: &Verneed,
    vernaux: &Vernaux,
) {
    let Some(name) = c_str(strtab, u64::from(vernaux.vna_name)) else { return };
    let file = c_str(strtab, u64::from(verneed.vn_file)).unwrap_or_default();
    put_version(names, vernaux.vna_other & !VERSYM_HIDDEN, NeededVersion { name, file });
}
/// A DSO's .gnu.version_r: for each version index (`vna_other`) the version that
/// a reference asks for and its library, up to any damage.
pub fn parse_verneed<'link>(data: &'link [u8], sections: &'link [Shdr]) -> Versions<NeededVersion<'link>> {
    let mut names = Vec::new();
    let Some(header) = sections.iter().find(|s| s.sh_type == SHT_GNU_VERNEED) else {
        return names;
    };
    let strtab = (sections.get(header.sh_link as usize))
        .and_then(|strtab| {
            let start = usize::try_from(strtab.sh_offset).ok()?;
            data.get(start..start.checked_add(usize::try_from(strtab.sh_size).ok()?)?)
        })
        .unwrap_or_default();
    let mut need = header.sh_offset;
    let end = need.saturating_add(header.sh_size);
    for _ in 0..header.sh_info {
        let Ok(&[verneed]) = cast_slice::<Verneed>(data, need, 1, "verneed") else {
            break;
        };
        let mut aux = need.saturating_add(u64::from(verneed.vn_aux));
        for _ in 0..verneed.vn_cnt {
            let Ok(&[vernaux]) = cast_slice::<Vernaux>(data, aux, 1, "vernaux") else {
                break;
            };
            put_need(&mut names, strtab, &verneed, &vernaux);
            if vernaux.vna_next == 0 {
                break;
            }
            aux = aux.saturating_add(u64::from(vernaux.vna_next));
        }
        if verneed.vn_next == 0 {
            break;
        }
        need = need.saturating_add(u64::from(verneed.vn_next));
        if need >= end {
            break;
        }
    }
    names
}

/// The string table that a section links to. Errors call the section `source` and the table `range_name`.
pub fn linked_strtab<'a>(
    data: &'a [u8],
    sections: &[Shdr],
    section: &Shdr,
    (name, source, range_name): (&str, &str, &str),
) -> Result<&'a [u8]> {
    let header = sections
        .get(section.sh_link as usize)
        .ok_or_else(|| missing_message(format!("{name}: bad {source} strtab link")))?;
    if header.sh_type != SHT_STRTAB {
        let sh_type = header.sh_type;
        return Err(msg(format!("{name}: {source} string table has type {sh_type} (expected SHT_STRTAB)")));
    }
    let start = header.sh_offset as usize;
    start
        .checked_add(header.sh_size as usize)
        .and_then(|end| data.get(start..end))
        .ok_or_else(|| missing_message(format!("{name}: {range_name} out of range")))
}
