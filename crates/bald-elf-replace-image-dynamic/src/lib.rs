//! What an image's dynamic tables say beyond its symbols: the definitions
//! its COPY relocations make and the version each import requires.

use bald_elf_replace_elf::{Elf, Rela, Symbol, Writes, string};
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_RELA, STB_LOCAL, STT_OBJECT};
use bald_failure::Failure;
use bald_par::Par;
use rustc_hash::FxHashSet;

/// Let the `.dynamic` entry of each tag in `told` say the value next to it,
/// if there is one. `get` tells where the entry of a tag is, and its value
/// before. `None` if a tag that gets a value has no entry.
pub fn tell(
    get: impl Fn(u64) -> Option<(u64, u64)>,
    writes: &mut Writes,
    told: &[(i64, Option<u64>)],
) -> Result<(), Failure> {
    for &(tag, value) in told {
        if let Some(value) = value {
            let (at, _) = get(tag as u64).ok_or(Failure::Malformed)?;
            writes.put(at + 8, value.to_le_bytes().to_vec());
        }
    }
    Ok(())
}

/// A COPY relocation's definition: its name, `.dynsym` index and symbol.
pub struct Definition<'a> {
    pub name: &'a [u8],
    pub index: u32,
    pub symbol: Symbol,
}

/// The dynamic relocations of kind `copy`, in their order. A
/// position-independent image has millions of others, which are not
/// decoded for this.
fn copy_relocations(par: &Par, elf: &Elf<'_>, dynsym: Option<usize>, copy: u32) -> Vec<Rela> {
    let dynsym = dynsym.map(|i| i as u32);
    let dynamic = |section: &bald_elf_replace_elf::Section| {
        section.kind == SHT_RELA && section.flags & SHF_ALLOC != 0 && Some(section.link) == dynsym
    };
    let tables = elf.sections.iter().enumerate().filter(|(_, section)| dynamic(section));
    tables.flat_map(|(i, _)| elf.relas_of(par, i, copy)).collect()
}

/// The definitions the image's COPY relocations (of kind `copy`) make,
/// checked: each an object symbol of its own name in a writable section.
pub fn copy_definitions<'a>(
    par: &Par,
    elf: &Elf<'a>,
    dynsym: Option<usize>,
    copy: u32,
) -> Result<Vec<Definition<'a>>, String> {
    let relocations = copy_relocations(par, elf, dynsym, copy);
    if relocations.is_empty() {
        return Ok(Vec::new());
    }
    let table = dynsym.ok_or("COPY relocations have no dynamic symbols")?;
    let symbols = elf.symbols(par, table).ok_or("unreadable COPY symbols")?;
    let mut definitions = Vec::new();
    let mut names = FxHashSet::default();
    for r in &relocations {
        let symbol = *symbols.get(r.sym as usize).ok_or("invalid COPY symbol")?;
        let section = elf.sections.get(symbol.shndx as usize);
        if !symbol.in_section()
            || symbol.binding() == STB_LOCAL
            || symbol.kind() != STT_OBJECT
            || symbol.value != r.offset
            || section.is_none_or(|s| {
                s.flags & (SHF_ALLOC | SHF_WRITE) != SHF_ALLOC | SHF_WRITE
                    || symbol.value < s.addr
                    || symbol
                        .value
                        .checked_add(symbol.size)
                        .is_none_or(|end| s.addr.checked_add(s.size).is_none_or(|limit| end > limit))
            })
        {
            return Err("invalid COPY definition".into());
        }
        let name = elf.symbol_name(table, symbol).ok_or("bad COPY name")?;
        if name.is_empty() || !names.insert(name) {
            return Err("ambiguous COPY definitions".into());
        }
        definitions.push(Definition { name, index: r.sym, symbol });
    }
    Ok(definitions)
}

/// The version required by an imported dynamic-symbol index.
pub fn import_version<'a>(elf: &Elf<'a>, index: u32) -> Result<Option<&'a [u8]>, String> {
    let Some(table) = elf.find(b".gnu.version") else {
        return Ok(None);
    };
    let versions = elf.bytes(table).ok_or("malformed symbol versions")?;
    let version =
        bald_elf_replace_elf::u16_at(versions, index as usize * 2).ok_or("missing imported symbol version")? & 0x7fff;
    if version < 2 {
        return Ok(None);
    }
    let table = elf.find(b".gnu.version_r").ok_or("missing required symbol versions")?;
    let bytes = elf.bytes(table).ok_or("malformed required symbol versions")?;
    let strings = elf.bytes(elf.sections[table].link as usize).ok_or("missing version strings")?;
    let word = |at| bald_elf_replace_elf::u32_at(bytes, at).ok_or("truncated required version");
    let mut at = 0;
    for _ in 0..bytes.len() / 16 {
        let count = bald_elf_replace_elf::u16_at(bytes, at + 2).ok_or("truncated version count")?;
        let mut aux = at.checked_add(word(at + 8)? as usize).ok_or("version offset overflow")?;
        for _ in 0..usize::from(count).min(bytes.len() / 16) {
            let other = bald_elf_replace_elf::u16_at(bytes, aux + 6).ok_or("truncated version auxiliary")? & 0x7fff;
            if other == version {
                return string(strings, word(aux + 8)?).map(Some).ok_or_else(|| "bad required version name".into());
            }
            let next = word(aux + 12)? as usize;
            if next == 0 {
                break;
            }
            aux = aux.checked_add(next).ok_or("version offset overflow")?;
        }
        let next = word(at + 12)? as usize;
        if next == 0 {
            break;
        }
        at = at.checked_add(next).ok_or("version offset overflow")?;
    }
    Err("imported symbol has no matching version requirement".into())
}
