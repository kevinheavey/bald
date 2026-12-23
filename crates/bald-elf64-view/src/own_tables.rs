//! Tables of the program's own inside the compiler's sections.
//!
//! `__attribute__((section(".data.cmds")))` puts entries of several objects
//! in `.data`, where the first and last object can bound them as they would
//! `.cmds`: the place of each entry has a meaning. `-fdata-sections` names a
//! section alike, but after the symbol it is for.

use crate::{Elf64View, SymbolTable};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_TLS, SHT_SYMTAB};

/// The compiler's sections, before the name of a symbol. One that starts
/// another comes after it.
const PREFIXES: [&[u8]; 14] = [
    b".data.rel.ro.local.",
    b".data.rel.local.",
    b".data.rel.ro.",
    b".data.rel.",
    b".ldata.rel.ro.",
    b".lrodata.",
    b".ldata.",
    b".lbss.",
    b".rodata.",
    b".srodata.",
    b".data.",
    b".sdata.",
    b".sbss.",
    b".bss.",
];

/// The symbol a section called `name` is for, if a compiler named it.
fn symbol_of(name: &[u8]) -> Option<&[u8]> {
    // The common ones, `.text.f` and `.rela.text.f`, are not looked for.
    if !matches!(name.get(1), Some(b'd' | b'r' | b'b' | b's' | b'l')) || name.starts_with(b".rela.") {
        return None;
    }
    if matches!(name, b".data.rel" | b".data.rel.ro" | b".data.rel.local" | b".data.rel.ro.local" | b".ldata.rel.ro") {
        return None;
    }
    let symbol = PREFIXES.iter().find_map(|prefix| name.strip_prefix(*prefix))?;
    // By how often it is used, as LLVM may split data.
    let symbol = [&b"unlikely."[..], b"hot."].iter().find_map(|prefix| symbol.strip_prefix(*prefix)).unwrap_or(symbol);
    // The assembler leaves local labels out of the symbol table.
    (!symbol.is_empty() && !symbol.starts_with(b".L") && !matches!(symbol, b"unlikely" | b"hot")).then_some(symbol)
}

/// Whether the object of `view`, which is `data`, has such a table.
pub fn any(view: Elf64View<'_>, data: &[u8]) -> bool {
    const NOT: u64 = SHF_MERGE | SHF_EXECINSTR | SHF_TLS;
    let mut named: Vec<Option<&[u8]>> = Vec::new();
    for (index, section) in view.sections().enumerate() {
        if section.flags() & (SHF_ALLOC | NOT) == SHF_ALLOC
            && section.size() != 0
            && let Some(symbol) = view.section_name(section).and_then(symbol_of)
        {
            named.resize(view.section_count(), None);
            named[index] = Some(symbol);
        }
    }
    if named.is_empty() {
        return false;
    }
    let table = view.sections().find(|section| section.section_type() == SHT_SYMTAB);
    let names = table.and_then(|table| view.section(table.link() as usize)?.file_range(data.len()));
    let (Some(table), Some(names)) = (table.and_then(|table| SymbolTable::parse(data, table).ok()), names) else {
        return true;
    };
    let names = &data[names];
    let after = |offset: u32| names.get(offset as usize..).unwrap_or_default();
    // Most are for a symbol in them, which is found without a search.
    for symbol in table.symbols() {
        if let Some(entry) = named.get_mut(usize::from(symbol.section_index()))
            && let Some(name) = *entry
            && after(symbol.name_offset()).strip_prefix(name).is_some_and(|rest| rest.first() == Some(&0))
        {
            *entry = None;
        }
    }
    // A function's jump tables are apart from it.
    let mut left: Vec<&[u8]> = named.into_iter().flatten().collect();
    left.sort_unstable();
    left.dedup();
    let mut found = vec![false; left.len()];
    let mut missing = left.len();
    for symbol in table.symbols() {
        if missing == 0 {
            break;
        }
        let name = after(symbol.name_offset());
        let name = name.split(|&byte| byte == 0).next().unwrap_or_default();
        if let Ok(at) = left.binary_search(&name)
            && !std::mem::replace(&mut found[at], true)
        {
            missing -= 1;
        }
    }
    missing != 0
}

#[cfg(test)]
mod tests {
    use super::symbol_of;

    #[test]
    fn compilers_name_sections_after_symbols() {
        for (name, symbol) in [
            (&b".data.cmds"[..], &b"cmds"[..]),
            (b".data.rel.ro.local.names", b"names"),
            (b".data.rel.ro._ZTV1A", b"_ZTV1A"),
            (b".rodata.unlikely.f", b"f"),
            (b".rodata.CSWTCH.5", b"CSWTCH.5"),
            (b".bss._ZGVZ1fvE1a", b"_ZGVZ1fvE1a"),
        ] {
            assert_eq!(symbol_of(name), Some(symbol), "{}", name.escape_ascii());
        }
        for name in [
            &b".data"[..],
            b".data.rel",
            b".data.rel.ro",
            b".data.rel.ro.local",
            b".data.rel.local",
            b".rodata..LC0",
            b".text.f",
            b".cmds",
            b".rela.data.x",
        ] {
            assert_eq!(symbol_of(name), None, "{}", name.escape_ascii());
        }
    }
}
