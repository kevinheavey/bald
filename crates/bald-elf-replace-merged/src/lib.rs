//! What an edited object still has in data that a link merges, where no range of the image is the object's own.
use bald_elf_replace_elf::{Elf, Symbol, span};
use bald_elf_types::{SHF_MERGE, SHT_SYMTAB, STB_WEAK};

/// Whether the edited object `now` still has the weak `name` that `image` defines as `held`, with the same bytes, in data
/// that a link merges. rustc has most objects define `__rustc_debug_gdb_scripts_section__` so.
pub fn keeps_merged(par: &bald_par::Par, now: &[u8], name: &[u8], image: &Elf<'_>, held: Symbol) -> bool {
    let bytes = |elf: &Elf<'_>, symbol: Symbol| {
        let section = elf.sections.get(symbol.shndx as usize)?;
        let at = symbol.value.checked_sub(section.addr)?;
        span(section.bytes(elf.data)?, at, symbol.size).map(<[u8]>::to_vec)
    };
    let kept = || {
        let elf = Elf::parse(now)?;
        let table = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB)?;
        let same = |s: &Symbol| {
            (s.info, s.other, s.size) == (held.info, held.other, held.size)
                && elf.sections.get(s.shndx as usize).is_some_and(|section| section.flags & SHF_MERGE != 0)
                && elf.symbol_name(table, *s) == Some(name)
        };
        let symbol = elf.symbols(par, table)?.into_iter().find(same)?;
        Some(bytes(&elf, symbol)? == bytes(image, held)?)
    };
    held.binding() == STB_WEAK && held.size != 0 && kept() == Some(true)
}
