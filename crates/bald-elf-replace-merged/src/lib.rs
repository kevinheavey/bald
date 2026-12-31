//! What an edited object still has in data that a link merges, where no range of the image is the object's own.
use bald_elf_replace_elf::{Elf, Symbol, span};
use bald_elf_types::{SHF_MERGE, SHT_SYMTAB, STB_WEAK};
use rustc_hash::FxHashMap;

/// The weak names that an edited object defines in data that a link merges.
pub struct Merged<'a> {
    elf: Elf<'a>,
    named: FxHashMap<&'a [u8], Symbol>,
}

fn bytes<'a>(elf: &Elf<'a>, symbol: Symbol) -> Option<&'a [u8]> {
    let section = elf.sections.get(symbol.shndx as usize)?;
    let at = symbol.value.checked_sub(section.addr)?;
    span(section.bytes(elf.data)?, at, symbol.size)
}

impl<'a> Merged<'a> {
    /// Those of the object `now`, if it is readable.
    pub fn of(par: &bald_par::Par, now: &'a [u8]) -> Option<Self> {
        let elf = Elf::parse(now)?;
        let table = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB)?;
        let merged = |s: &Symbol| {
            let section = elf.sections.get(s.shndx as usize);
            s.binding() == STB_WEAK && section.is_some_and(|section| section.flags & SHF_MERGE != 0)
        };
        let mut named = FxHashMap::default();
        for symbol in elf.symbols(par, table)?.into_iter().filter(merged) {
            if let Some(name) = elf.symbol_name(table, symbol) {
                named.entry(name).or_insert(symbol);
            }
        }
        Some(Self { elf, named })
    }

    /// Whether the object still has the weak `name` that `image` defines as `held`, with the same bytes. rustc has most
    /// objects define `__rustc_debug_gdb_scripts_section__` so.
    pub fn keeps(&self, name: &[u8], image: &Elf<'_>, held: Symbol) -> bool {
        let same = |s: &&Symbol| (s.info, s.other, s.size) == (held.info, held.other, held.size);
        let symbol = self.named.get(name).filter(same).filter(|_| held.binding() == STB_WEAK && held.size != 0);
        symbol.is_some_and(|&symbol| {
            let had = bytes(image, held);
            had.is_some() && bytes(&self.elf, symbol) == had
        })
    }
}
