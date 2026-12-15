//! Read the lookup surface of a frozen x86-64 ELF dependency. The caller
//! supplies the trusted DSO bytes and chooses the dependency order. This
//! reader does not establish how the DSO itself was linked or loaded.
#![forbid(unsafe_code)]

pub mod archive;
pub mod binding;
pub mod lookup;
pub mod upgrade;

use bald_validate_dynsym::{Export, Library};
use bald_validate_elf::{Elf, ReadError, Section, Symbol, hash, parse_pie};
use object::LittleEndian as Le;
use object::elf;
use object::read::elf::{Dyn, FileHeader, SectionTable, VersionIndex};
use std::collections::{BTreeMap, BTreeSet};

type Header = elf::FileHeader64<Le>;
type Result<T> = std::result::Result<T, ReadError>;

fn malformed(err: object::Error) -> ReadError {
    ReadError::Malformed(err.to_string())
}

// Only inspect lookup tables. A provider can have unrelated relocations,
// program headers or startup sections outside the client link profile.
fn table<'a>(image: &Elf<'a>, kind: u32) -> Result<Option<Section<'a>>> {
    let mut matched = image.sections.iter().copied().filter(|s| s.kind == kind);
    let Some(s) = matched.next() else {
        return Ok(None);
    };
    if matched.next().is_some() || !mapped(image, s) {
        return Err(format!("duplicate or unmapped provider table {kind:#x}").into());
    }
    Ok(Some(s))
}

fn mapped(image: &Elf<'_>, s: Section<'_>) -> bool {
    s.flags & 2 != 0
        && image.segments.iter().any(|p| {
            let Some(delta) = s.addr.checked_sub(p.vaddr) else {
                return false;
            };
            p.kind == elf::PT_LOAD
                && p.flags & elf::PF_R != 0
                && p.offset.checked_add(delta) == Some(s.offset)
                && delta.checked_add(s.size).is_some_and(|end| end <= p.filesz && end <= p.memsz)
        })
}

struct Tags<'a>(&'a [elf::Dyn64<Le>]);

impl Tags<'_> {
    fn get(&self, tag: u32) -> Result<Option<u64>> {
        let mut values = self.0.iter().filter(|entry| entry.tag32(Le) == Some(tag));
        let result = values.next().map(|d| d.d_val(Le));
        if values.next().is_some() {
            return Err(format!("duplicate provider tag {tag:#x}").into());
        }
        Ok(result)
    }

    fn require(&self, tag: u32, expected: Option<u64>) -> Result<()> {
        if self.get(tag)? != expected {
            return Err(format!("wrong provider tag {tag:#x}").into());
        }
        Ok(())
    }
}

fn definitions<'a>(
    bytes: &'a [u8],
    sections: &SectionTable<'a, Header>,
    s: Section<'a>,
    soname: &[u8],
) -> Result<BTreeMap<u16, &'a [u8]>> {
    let (mut records, strings) =
        sections.gnu_verdef(Le, bytes).map_err(malformed)?.ok_or("missing version definitions")?;
    let strings = sections.strings(Le, bytes, strings).map_err(malformed)?;
    let mut names = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut consumed = 0;
    while let Some((def, mut aux)) = records.next().map_err(malformed)? {
        let index = def.vd_ndx.get(Le);
        let count = usize::from(def.vd_cnt.get(Le));
        let flags = def.vd_flags.get(Le);
        let next = def.vd_next.get(Le) as usize;
        let size = 20 + 8 * count;
        if def.vd_version.get(Le) != elf::VER_DEF_CURRENT
            || count == 0
            || def.vd_aux.get(Le) != 20
            || index == 0
            || index & elf::VERSYM_HIDDEN != 0
            || flags & !(elf::VER_FLG_BASE | elf::VER_FLG_WEAK) != 0
            || (flags & elf::VER_FLG_BASE != 0) != (index == 1)
            || next != 0 && next != size
        {
            return Err("unsupported version definition layout".into());
        }
        consumed += size;
        // The first Verdaux names the definition. Other entries name
        // ancestors and must not be added as aliases for this version.
        for n in 0..count {
            let item = aux.next().map_err(malformed)?.ok_or("missing version name")?;
            let name = item.name(Le, strings).map_err(malformed)?;
            if name.is_empty() || item.vda_next.get(Le) != if n + 1 < count { 8 } else { 0 } {
                return Err("invalid auxiliary version record".into());
            }
            if n == 0
                && (index == 1 && name != soname
                    || hash::sysv(name) != def.vd_hash.get(Le)
                    || names.insert(index, name).is_some()
                    // The base identifies the DSO. A public version node can
                    // have the same spelling without aliasing another node.
                    || index != 1 && !seen.insert(name))
            {
                return Err("inconsistent provider version definition".into());
            }
        }
        if (next == 0) != (consumed == s.data.len()) {
            return Err("invalid end of provider definitions".into());
        }
    }
    if names.len() != s.info || !names.contains_key(&1) {
        return Err("invalid provider definition count or base".into());
    }
    Ok(names)
}

// The GNU table can omit imports at the front of .dynsym. Retain the
// first covered row so no externally visible definition escapes the walk.
fn check_hash(names: &[&[u8]], sysv: Option<Section<'_>>, gnu: Option<Section<'_>>) -> Result<usize> {
    if sysv.is_none() && gnu.is_none() {
        return Err("missing provider hash".into());
    }
    if let Some(s) = sysv {
        hash::check_sysv(s.data, names.len(), |i| names[i])?;
    }
    let mut first = 1;
    if let Some(s) = gnu {
        first = u32::from_le_bytes(s.data.get(4..8).ok_or("short GNU hash")?.try_into().unwrap()) as usize;
        if first > names.len() {
            return Err("GNU hash outside symbols".into());
        }
        hash::check_gnu(s.data, first..names.len(), |i| names[i])?;
    }
    Ok(first)
}

/// Read exported definitions while preserving the original symbol indices,
/// visibility, binding and the distinction between @ and @@ versions.
pub fn read(bytes: &[u8]) -> Result<Library<'_>> {
    let image = parse_pie(bytes)?;
    let sections = Header::parse(bytes).and_then(|h| h.sections(Le, bytes)).map_err(malformed)?;
    let dynamic = table(&image, elf::SHT_DYNAMIC)?.ok_or("missing provider dynamic section")?;
    let mut pointers = image.segments.iter().filter(|p| p.kind == elf::PT_DYNAMIC);
    let p = pointers.next().ok_or("missing provider PT_DYNAMIC")?;
    if pointers.next().is_some()
        || (p.vaddr, p.offset, p.filesz) != (dynamic.addr, dynamic.offset, dynamic.size)
        || p.memsz < p.filesz
        || dynamic.entsize != 16
    {
        return Err("wrong provider PT_DYNAMIC".into());
    }
    let (entries, str_idx) = sections.dynamic(Le, bytes).map_err(malformed)?.ok_or("missing provider tags")?;
    let end = entries.iter().position(|e| e.tag32(Le) == Some(elf::DT_NULL)).ok_or("unterminated provider tags")?;
    let tags = Tags(&entries[..end]);
    let dynsym = table(&image, elf::SHT_DYNSYM)?.ok_or("missing provider symbols")?;
    let symbols = sections.symbols(Le, bytes, elf::SHT_DYNSYM).map_err(malformed)?;
    let strings = image.sections[str_idx.0];
    if symbols.string_section() != str_idx
        || strings.kind != elf::SHT_STRTAB
        || !mapped(&image, strings)
        || strings.data.first() != Some(&0)
        || strings.data.last() != Some(&0)
        || dynsym.data.get(..24) != Some(&[0; 24])
        || dynsym.info == 0
        || dynsym.info > symbols.len()
    {
        return Err("invalid dynamic symbols or strings".into());
    }
    for (tag, value) in [
        (elf::DT_SYMTAB, dynsym.addr),
        (elf::DT_SYMENT, 24),
        (elf::DT_STRTAB, strings.addr),
        (elf::DT_STRSZ, strings.size),
    ] {
        tags.require(tag, Some(value))?;
    }
    let at = u32::try_from(tags.get(elf::DT_SONAME)?.ok_or("missing provider SONAME")?)
        .map_err(|_| "invalid provider SONAME offset")?;
    let soname = symbols.strings().get(at).map_err(|_| "invalid provider SONAME")?;
    if soname.is_empty() || soname.contains(&b'/') {
        return Err(ReadError::Unsupported("empty or path-like SONAME".into()));
    }
    let mut names = Vec::with_capacity(symbols.len());
    for s in symbols.iter() {
        names.push(symbols.symbol_name(Le, s).map_err(malformed)?);
    }
    let linked = |kind, tag, index| -> Result<_> {
        let s = table(&image, kind)?;
        tags.require(tag, s.map(|t| t.addr))?;
        if s.is_some_and(|t| t.link != index) {
            return Err("provider table links wrong symbols or strings".into());
        }
        Ok(s)
    };
    let sym_idx = symbols.section().0;
    let first = check_hash(
        &names,
        linked(elf::SHT_HASH, elf::DT_HASH, sym_idx)?,
        linked(elf::SHT_GNU_HASH, elf::DT_GNU_HASH, sym_idx)?,
    )?;
    let versions = linked(elf::SHT_GNU_VERSYM, elf::DT_VERSYM, sym_idx)?;
    let defs = linked(elf::SHT_GNU_VERDEF, elf::DT_VERDEF, str_idx.0)?;
    tags.require(elf::DT_VERDEFNUM, defs.map(|s| s.info as u64))?;
    let mut defined = BTreeMap::new();
    if let Some(defs) = defs {
        if versions.is_none() {
            return Err("version definitions without version indices".into());
        }
        defined = definitions(bytes, &sections, defs, soname)?;
    }
    let indices = sections.gnu_versym(Le, bytes).map_err(malformed)?.map(|(v, _)| v);
    if indices.is_some_and(|v| v.len() != names.len() || v[0].0.get(Le) != 0) {
        return Err("invalid provider version indices".into());
    }
    let mut exports = Vec::new();
    let mut keys = BTreeSet::new();
    let mut defaults = BTreeSet::new();
    for (row, s) in symbols.iter().enumerate().skip(1) {
        let section = s.st_shndx.get(Le);
        let local = s.st_bind() == elf::STB_LOCAL;
        if (row < dynsym.info) != local {
            return Err("invalid dynamic symbol binding order".into());
        }
        if local || section == elf::SHN_UNDEF {
            continue;
        }
        let index = VersionIndex(indices.map_or(elf::VER_NDX_GLOBAL, |v| v[row].0.get(Le)));
        if index.is_local() || matches!(s.st_visibility(), elf::STV_HIDDEN | elf::STV_INTERNAL) {
            continue;
        }
        let name = names[row];
        if row < first
            || name.is_empty()
            || s.st_other > 3
            || index.is_global() && index.is_hidden()
            || section != elf::SHN_ABS && section as usize >= image.sections.len()
        {
            return Err(format!("invalid provider definition at row {row}").into());
        }
        if !matches!(s.st_bind(), elf::STB_GLOBAL | elf::STB_WEAK | elf::STB_GNU_UNIQUE)
            || !matches!(
                s.st_type(),
                elf::STT_FUNC | elf::STT_OBJECT | elf::STT_TLS | elf::STT_NOTYPE | elf::STT_GNU_IFUNC
            )
        {
            return Err(ReadError::Unsupported(format!("provider symbol type or binding at row {row}")));
        }
        let version = if index.is_global() {
            None
        } else {
            Some(*defined.get(&index.index()).ok_or("undefined provider version")?)
        };
        let default = !index.is_hidden();
        if !keys.insert((name, version)) || default && !defaults.insert(name) {
            return Err("ambiguous provider symbol version".into());
        }
        let symbol = Symbol {
            name,
            bind: s.st_bind(),
            kind: s.st_type(),
            vis: s.st_visibility(),
            section: section.into(),
            value: s.st_value.get(Le),
            size: s.st_size.get(Le),
        };
        exports.push(Export { row, symbol, version, default });
    }
    Ok(Library::external_image(soname, exports, &image))
}
