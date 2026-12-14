//! The loader follows PT_DYNAMIC, while a checker names sections.
//! Bind those views before inspecting any profile-specific contents.
use crate::ReadError::Unsupported;
use crate::{Elf, ReadError, Section};
use object::elf;
use std::collections::BTreeMap;

/// Recognize a hosted executable after the mapping checker has validated
/// its interpreter and dynamic table. A shared object or a self-contained
/// PIE must not inherit the hosted startup conventions.
pub fn is_client(image: &Elf<'_>) -> bool {
    matches!(image.kind, elf::ET_EXEC | elf::ET_DYN)
        && image.segments.iter().any(|p| p.kind == elf::PT_DYNAMIC)
        && image.segments.iter().any(|p| p.kind == elf::PT_INTERP)
}

pub struct Tables<'a> {
    pub symbols: Section<'a>,
    pub strings: Section<'a>,
    pub sysv: Option<Section<'a>>,
    pub gnu: Option<Section<'a>>,
    pub tags: Tags,
    sections: BTreeMap<&'a [u8], (usize, Section<'a>)>,
}

impl<'a> Tables<'a> {
    pub fn section(&self, name: &[u8]) -> Option<Section<'a>> {
        self.sections.get(name).map(|&(_, section)| section)
    }
}

/// Resolve an offset in a checked ELF dynamic string table.
pub fn string(data: &[u8], offset: impl Into<u64>) -> Result<&[u8], ReadError> {
    let at = u32::try_from(offset.into()).map_err(|_| "invalid .dynstr index")? as usize;
    let tail = data.get(at..).ok_or("offset outside .dynstr")?;
    let end = tail.iter().position(|&b| b == 0).ok_or("unterminated dynamic name")?;
    Ok(&tail[..end])
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

pub struct Tags {
    single: BTreeMap<u32, u64>,
    needed: Vec<u64>,
}

impl Tags {
    fn read(data: &[u8]) -> Result<Self, ReadError> {
        let mut tags = BTreeMap::new();
        let mut needed = Vec::new();
        let mut done = false;
        for row in data.as_chunks::<16>().0 {
            let tag = u32::try_from(word(row)).map_err(|_| Unsupported("64-bit dynamic tag".into()))?;
            let value = word(&row[8..]);
            if tag == elf::DT_NEEDED && !done {
                needed.push(value);
            } else if tag == elf::DT_NULL && value == 0 {
                done = true;
            } else if done || tag == elf::DT_NULL || tags.insert(tag, value).is_some() {
                return Err(format!("invalid or repeated dynamic tag {tag:#x}").into());
            }
        }
        if !done {
            return Err("missing DT_NULL".into());
        }
        Ok(Self { single: tags, needed })
    }

    pub fn require(&mut self, tag: u32, expected: u64) -> Result<(), ReadError> {
        let actual = self.single.remove(&tag);
        if actual != Some(expected) {
            return Err(format!("dynamic tag {tag:#x} expected {expected:#x}, found {actual:x?}").into());
        }
        Ok(())
    }

    pub fn take(&mut self, tag: u32) -> Option<u64> {
        self.single.remove(&tag)
    }

    /// DT_NEEDED is ordered and may occur more than once.
    pub fn take_needed(&mut self) -> Vec<u64> {
        std::mem::take(&mut self.needed)
    }

    pub fn finish(self) -> Result<(), ReadError> {
        if !self.needed.is_empty() {
            return Err(Unsupported("unexpected DT_NEEDED".into()));
        }
        if let Some((tag, _)) = self.single.first_key_value() {
            return Err(Unsupported(format!("unexpected dynamic tag {tag:#x}")));
        }
        Ok(())
    }
}

fn program_headers(image: &Elf<'_>, dynamic: &Section<'_>) -> Result<(), ReadError> {
    if !matches!(image.kind, elf::ET_DYN | elf::ET_EXEC) {
        return Err("expected dynamic image".into());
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

/// Called after PT_LOAD checks. The caller supplies its permitted section
/// names, checks all returned tables, consumes the remaining tags, and
/// calls Tags::finish to rule out unaccounted loader behavior.
pub fn read<'a>(image: &Elf<'a>, generated: impl Fn(&[u8]) -> bool) -> Result<Tables<'a>, ReadError> {
    let mut sections = BTreeMap::new();
    for (i, &s) in image.sections.iter().enumerate() {
        if generated(s.name) {
            if sections.insert(s.name, (i, s)).is_some() {
                return Err(format!("duplicate {}", String::from_utf8_lossy(s.name)).into());
            }
        } else if s.kind == elf::SHT_RELA && s.flags == 64 && !image.relas.is_empty() {
            continue; // Explicitly decoded --emit-relocs records, checked by the final-link validator.
        } else if matches!(
            s.kind,
            elf::SHT_DYNAMIC
                | elf::SHT_DYNSYM
                | elf::SHT_HASH
                | elf::SHT_GNU_HASH
                | elf::SHT_RELA
                | elf::SHT_RELR
                | elf::SHT_REL
                | elf::SHT_GNU_VERNEED
                | elf::SHT_GNU_VERSYM
                | elf::SHT_GNU_VERDEF
        ) {
            return Err(format!("unexpected dynamic table in section {i}").into());
        }
    }
    let &(str_idx, strings) = sections.get(b".dynstr".as_slice()).ok_or("missing .dynstr")?;
    let &(sym_idx, symbols) = sections.get(b".dynsym".as_slice()).ok_or("missing .dynsym")?;
    let &(_, dynamic) = sections.get(b".dynamic".as_slice()).ok_or("missing .dynamic")?;
    for (&name, &(i, s)) in &sections {
        let expected = match name {
            b".dynstr" => (elf::SHT_STRTAB, 2, 1, 0, 0, 0),
            b".dynsym" => (elf::SHT_DYNSYM, 2, 8, 24, str_idx, 1),
            b".dynamic" => (elf::SHT_DYNAMIC, 3, 8, 16, str_idx, 0),
            b".hash" => (elf::SHT_HASH, 2, 4, 4, sym_idx, 0),
            b".gnu.hash" => (elf::SHT_GNU_HASH, 2, 8, 0, sym_idx, 0),
            b".rela.dyn" => (elf::SHT_RELA, 2, 8, 24, sym_idx, 0),
            b".relr.dyn" => (elf::SHT_RELR, 2, 8, 8, 0, 0),
            b".gnu.version" => (elf::SHT_GNU_VERSYM, 2, 2, 2, sym_idx, 0),
            b".interp" => (elf::SHT_PROGBITS, 2, 1, 0, 0, 0),
            b".plt" if s.entsize == 32 => (elf::SHT_PROGBITS, 6, 16, 32, 0, 0),
            b".plt.got" if s.entsize == 16 => (elf::SHT_PROGBITS, 6, 16, 16, 0, 0),
            b".plt" | b".plt.sec" => (elf::SHT_PROGBITS, 6, 16, 16, 0, 0),
            b".iplt" => (elf::SHT_PROGBITS, 6, 16, 0, 0, 0),
            b".igot" => (elf::SHT_PROGBITS, 3, 8, 0, 0, 0),
            b".plt.got" => (elf::SHT_PROGBITS, 6, 8, 8, 0, 0),
            b".got" | b".got.plt" if matches!(s.entsize, 0 | 8) => (elf::SHT_PROGBITS, 3, 8, s.entsize, 0, 0),
            b".rela.plt" => {
                let &(got, _) = sections
                    .get(b".got.plt".as_slice())
                    .or_else(|| sections.get(b".got".as_slice()))
                    .ok_or("missing PLT GOT")?;
                (elf::SHT_RELA, 0x42, 8, 24, sym_idx, got)
            }
            b".gnu.version_r" => (elf::SHT_GNU_VERNEED, 2, 8, 0, str_idx, s.info),
            b".gnu.version_d" => (elf::SHT_GNU_VERDEF, 2, 4, 0, str_idx, s.info),
            _ => return Err("unknown generated section".into()),
        };
        let align = if expected.2 == 4 && s.align == 8 { 4 } else { s.align };
        if (s.kind, s.flags, align, s.entsize, s.link, s.info) != expected
            || s.data.len() as u64 != s.size
            || !s.size.is_multiple_of(if name == b".plt" { 16 } else { s.entsize.max(1) })
            || !s.addr.is_multiple_of(s.align)
        {
            return Err(format!("malformed {} header in section {i}", String::from_utf8_lossy(name)).into());
        }
    }
    if strings.data.first() != Some(&0) || strings.data.last() != Some(&0) || symbols.data.get(..24) != Some(&[0; 24]) {
        return Err("missing dynamic symbol or string sentinel".into());
    }
    if !generated(b".interp") && image.segments.iter().any(|p| p.kind == elf::PT_INTERP) {
        return Err(Unsupported("interpreter".into()));
    }
    program_headers(image, &dynamic)?;
    let mut tags = Tags::read(dynamic.data)?;
    tags.require(elf::DT_SYMTAB, symbols.addr)?;
    tags.require(elf::DT_SYMENT, 24)?;
    tags.require(elf::DT_STRTAB, strings.addr)?;
    tags.require(elf::DT_STRSZ, strings.size)?;
    let sysv = sections.get(b".hash".as_slice()).map(|&(_, s)| s);
    let gnu = sections.get(b".gnu.hash".as_slice()).map(|&(_, s)| s);
    if sysv.is_none() && gnu.is_none() {
        return Err("no dynamic symbol hash".into());
    }
    if let Some(hash) = sysv {
        tags.require(elf::DT_HASH, hash.addr)?;
    }
    if let Some(hash) = gnu {
        tags.require(elf::DT_GNU_HASH, hash.addr)?;
    }
    Ok(Tables { symbols, strings, sysv, gnu, tags, sections })
}
