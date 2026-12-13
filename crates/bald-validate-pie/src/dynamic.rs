//! Tie the bytes consumed by the loader to the sections inspected by the
//! checker. No symbol can be imported, exported or looked up in this profile.

use crate::{generated, word};
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section};
use object::elf;
use std::collections::BTreeMap;

const DT_RELRSZ: u32 = 35;
const DT_RELR: u32 = 36;
const DT_RELRENT: u32 = 37;

pub(super) struct Tables<'a> {
    pub rela: &'a [u8],
    pub relr: &'a [u8],
}

struct Tags(BTreeMap<u32, u64>);

impl Tags {
    fn read(data: &[u8]) -> Result<Self, ReadError> {
        let mut tags = BTreeMap::new();
        let mut done = false;
        for row in data.as_chunks::<16>().0 {
            let tag = u32::try_from(word(row)).map_err(|_| Unsupported("64-bit dynamic tag".into()))?;
            let value = word(&row[8..]);
            if tag == elf::DT_NULL && value == 0 {
                done = true;
            } else if done || tag == elf::DT_NULL || tags.insert(tag, value).is_some() {
                return Err(format!("invalid or repeated dynamic tag {tag:#x}").into());
            }
        }
        if !done {
            return Err("missing DT_NULL".into());
        }
        Ok(Self(tags))
    }

    fn require(&mut self, tag: u32, expected: u64) -> Result<(), ReadError> {
        let actual = self.0.remove(&tag);
        if actual != Some(expected) {
            return Err(format!("dynamic tag {tag:#x} expected {expected:#x}, found {actual:x?}").into());
        }
        Ok(())
    }
}

fn program_headers(image: &Elf<'_>, dynamic: &Section<'_>) -> Result<(), ReadError> {
    if image.kind != elf::ET_DYN {
        return Err("expected ET_DYN".into());
    }
    if image.segments.iter().any(|p| p.kind == elf::PT_INTERP) {
        return Err(Unsupported("PIE interpreter".into()));
    }
    let mut headers = image.segments.iter().filter(|p| p.kind == elf::PT_DYNAMIC);
    let p = headers.next().ok_or("missing PT_DYNAMIC")?;
    if headers.next().is_some()
        || (p.vaddr, p.offset, p.filesz, p.memsz) != (dynamic.addr, dynamic.offset, dynamic.size, dynamic.size)
        || p.flags != elf::PF_R | elf::PF_W
        || p.align != 8
    {
        return Err("PT_DYNAMIC disagrees with .dynamic".into());
    }
    Ok(())
}

pub(super) fn check<'a>(image: &Elf<'a>) -> Result<Tables<'a>, ReadError> {
    let mut tables = BTreeMap::new();
    for (i, section) in image.sections.iter().enumerate() {
        if generated(section.name) {
            if tables.insert(section.name, (i, section)).is_some() {
                return Err(format!("duplicate {}", String::from_utf8_lossy(section.name)).into());
            }
        } else if matches!(
            section.kind,
            elf::SHT_DYNAMIC
                | elf::SHT_DYNSYM
                | elf::SHT_HASH
                | elf::SHT_GNU_HASH
                | elf::SHT_RELA
                | elf::SHT_RELR
                | elf::SHT_REL
        ) {
            return Err(format!("unexpected dynamic table in section {i}").into());
        }
    }
    let &(str_idx, strings) = tables.get(b".dynstr".as_slice()).ok_or("missing .dynstr")?;
    let &(sym_idx, symbols) = tables.get(b".dynsym".as_slice()).ok_or("missing .dynsym")?;
    let &(_, dynamic) = tables.get(b".dynamic".as_slice()).ok_or("missing .dynamic")?;
    for (&name, &(i, s)) in &tables {
        // sh_type, sh_flags, sh_addralign, sh_entsize, sh_link, sh_info.
        let expected = match name {
            b".dynstr" => (elf::SHT_STRTAB, 2, 1, 0, 0, 0),
            b".dynsym" => (elf::SHT_DYNSYM, 2, 8, 24, str_idx, 1),
            b".dynamic" => (elf::SHT_DYNAMIC, 3, 8, 16, str_idx, 0),
            b".hash" => (elf::SHT_HASH, 2, 4, 4, sym_idx, 0),
            b".gnu.hash" => (elf::SHT_GNU_HASH, 2, 8, 0, sym_idx, 0),
            b".rela.dyn" => (elf::SHT_RELA, 2, 8, 24, sym_idx, 0),
            b".relr.dyn" => (elf::SHT_RELR, 2, 8, 8, 0, 0),
            _ => return Err("unknown generated section".into()),
        };
        if (s.kind, s.flags, s.align, s.entsize, s.link, s.info) != expected
            || s.data.len() as u64 != s.size
            || !s.size.is_multiple_of(s.entsize.max(1))
            || !s.addr.is_multiple_of(s.align)
        {
            return Err(format!("malformed {} header in section {i}", String::from_utf8_lossy(name)).into());
        }
    }
    program_headers(image, dynamic)?;
    let mut tags = Tags::read(dynamic.data)?;
    tags.require(elf::DT_FLAGS_1, u64::from(elf::DF_1_PIE))?;
    tags.require(elf::DT_DEBUG, 0)?;
    tags.require(elf::DT_SYMTAB, symbols.addr)?;
    tags.require(elf::DT_SYMENT, 24)?;
    tags.require(elf::DT_STRTAB, strings.addr)?;
    tags.require(elf::DT_STRSZ, strings.size)?;
    if symbols.size != 24 || strings.size != 1 {
        return Err(Unsupported("nonempty PIE dynamic symbol or string table".into()));
    }
    if symbols.data != [0; 24] || strings.data != [0] {
        return Err("malformed dynamic symbol or string sentinel".into());
    }
    let sysv = tables.get(b".hash".as_slice());
    let gnu = tables.get(b".gnu.hash".as_slice());
    if sysv.is_none() && gnu.is_none() {
        return Err("no dynamic symbol hash".into());
    }
    if let Some((_, hash)) = sysv {
        tags.require(elf::DT_HASH, hash.addr)?;
        // One bucket, one chain, neither points at a symbol.
        if hash.data != [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] {
            return Err("invalid empty SysV hash".into());
        }
    }
    if let Some((_, hash)) = gnu {
        tags.require(elf::DT_GNU_HASH, hash.addr)?;
        // One bucket starting at symbol 1, one empty bloom word, no chains.
        if hash.data.len() != 28
            || hash.data[..12] != [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
            || hash.data[12] >= 32
            || hash.data[13..] != [0; 15]
        {
            return Err("invalid empty GNU hash".into());
        }
    }
    let mut result = Tables { rela: &[], relr: &[] };
    if let Some((_, s)) = tables.get(b".rela.dyn".as_slice()) {
        // GNU ld retains an empty .rela.dyn with a null DT_RELA when all sites are packed.
        tags.require(elf::DT_RELA, if s.size == 0 { 0 } else { s.addr })?;
        tags.require(elf::DT_RELASZ, s.size)?;
        tags.require(elf::DT_RELAENT, 24)?;
        if tags.0.contains_key(&elf::DT_RELACOUNT) {
            tags.require(elf::DT_RELACOUNT, s.size / 24)?;
        }
        result.rela = s.data;
    }
    if let Some((_, s)) = tables.get(b".relr.dyn".as_slice()) {
        tags.require(DT_RELR, s.addr)?;
        tags.require(DT_RELRSZ, s.size)?;
        tags.require(DT_RELRENT, 8)?;
        result.relr = s.data;
    }
    if let Some((tag, _)) = tags.0.first_key_value() {
        return Err(Unsupported(format!("unexpected dynamic tag {tag:#x}")));
    }
    Ok(result)
}
