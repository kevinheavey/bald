//! Copies of an object's tables with their odd values repaired.
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::SHN_COMMON;
use bald_input_storage::LinkStorage;

/// Cold BFD alignment repair; ordinary inputs use only the fused validation walk.
pub(crate) fn normalize_section_alignments<'a>(storage: &'a LinkStorage, sections: &'a [Shdr]) -> &'a [Shdr] {
    let normalized = storage.copy_slice(sections);
    for header in normalized.iter_mut() {
        header.sh_addralign &= header.sh_addralign.wrapping_neg();
    }
    normalized
}

/// Normalize x86-64 large commons only after the caller found one in validation.
pub(crate) fn normalize_large_commons<'a>(storage: &'a LinkStorage, symbols: &[Sym]) -> &'a [Sym] {
    normalize_index(storage, symbols, 0xff02, SHN_COMMON)
}

/// Rewrite a processor-specific section index found during symbol validation.
/// This keeps the original table borrowed for ordinary inputs.
pub(crate) fn normalize_index<'a>(storage: &'a LinkStorage, symbols: &[Sym], from: u16, to: u16) -> &'a [Sym] {
    storage
        .retain(
            symbols
                .iter()
                .map(|symbol| {
                    let mut symbol = *symbol;
                    if symbol.st_shndx == from {
                        symbol.st_shndx = to;
                    }
                    symbol
                })
                .collect::<Vec<_>>(),
        )
        .as_slice()
}

/// LLD drops a default-version suffix on references before symbol resolution.
pub(crate) fn lld_reference_names<'a>(
    storage: &'a LinkStorage,
    symbols: &'a [Sym],
    strings: &'a [u8],
) -> (&'a [Sym], &'a [u8]) {
    if bald_byte_search::find(b'@', strings).is_none() {
        return (symbols, strings);
    }
    let mut replacements = Vec::new();
    for (index, symbol) in symbols.iter().enumerate().filter(|(_, s)| s.is_undef()) {
        let name = bald_input_name::c_str(strings, symbol.st_name);
        if let Some(at) = name.windows(2).position(|w| w == b"@@") {
            replacements.push((index, &name[..at]));
        }
    }
    if replacements.is_empty() {
        return (symbols, strings);
    }
    let mut symbols = symbols.to_vec();
    let mut strings = strings.to_vec();
    for (index, name) in replacements {
        symbols[index].st_name = u32::try_from(strings.len()).expect("symbol string table fits u32");
        strings.extend_from_slice(name);
        strings.push(0);
    }
    (storage.retain(symbols).as_slice(), storage.retain(strings).as_slice())
}

#[test]
fn default_suffix_is_dropped_only_for_references_without_mutating_shared_strings() {
    let reference = Sym { st_name: 1, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let symbols = [reference, Sym { st_shndx: 1, ..reference }];
    let strings = b"\0foo@@NOPE\0";
    let storage = LinkStorage::new();
    let (symbols, strings) = lld_reference_names(&storage, &symbols, strings);
    assert_eq!(bald_input_name::c_str(strings, symbols[0].st_name), b"foo");
    assert_eq!(bald_input_name::c_str(strings, symbols[1].st_name), b"foo@@NOPE");
}
