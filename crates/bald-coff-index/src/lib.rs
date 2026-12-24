//! What a COFF object holds, noted once, so that a pass over a link's objects
//! that looks for something rare reads only the objects with some of it.
//!
//! A Debug Clang link selects objects with 30 million symbol records and 12.7
//! million sections. A pass over every one of them takes 10-30 ms of 12
//! workers, and planning made a dozen to find a few import headers, weak
//! externals or COMMON symbols, most often none.

use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};

/// An object's external symbols, and which rare kinds it has.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolIndex {
    /// The indices of the symbols of class EXTERNAL, ascending.
    pub externals: Box<[u32]>,
    /// Whether a symbol is of class WEAK_EXTERNAL.
    pub weak: bool,
    /// Whether an external symbol is COMMON.
    pub common: bool,
}

impl SymbolIndex {
    pub fn of(symbols: &[Symbol]) -> Self {
        let mut index = Self::default();
        let mut externals = Vec::new();
        for (at, symbol) in (0u32..).zip(symbols) {
            if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                externals.push(at);
                index.common |= symbol.common_size().is_some();
            }
            index.weak |= symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL;
        }
        index.externals = externals.into_boxed_slice();
        index
    }
}

/// Which families of rarely present sections an object has.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SectionFamilies(u8);

impl SectionFamilies {
    /// `.idata`, `.idata$N` and the delay-import tables `dlltool` writes in
    /// `.didat$N`: an import library's headers have some.
    pub const IDATA: Self = Self(1);
    pub const EDATA: Self = Self(2);
    /// `.rsrc` and every `.rsrc$N`.
    pub const RSRC: Self = Self(4);
    pub const CALL_GRAPH_PROFILE: Self = Self(8);

    /// The family of a section called `name`; empty for most.
    pub fn of(name: &[u8]) -> Self {
        match name {
            [b'.', b'i', b'd', b'a', b't', b'a', ..] | [b'.', b'd', b'i', b'd', b'a', b't', ..] => Self::IDATA,
            b".edata" => Self::EDATA,
            [b'.', b'r', b's', b'r', b'c', ..] => Self::RSRC,
            b".llvm.call-graph-profile" => Self::CALL_GRAPH_PROFILE,
            _ => Self(0),
        }
    }

    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn contains(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}

#[cfg(test)]
mod tests {
    use super::{SectionFamilies, SymbolIndex};
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};

    fn symbol(storage_class: u8, section_number: i32, value: u32) -> Symbol {
        Symbol { storage_class, section_number, value, ..Symbol::placeholder() }
    }

    #[test]
    fn index_lists_externals_and_notes_rare_kinds() {
        let defined = symbol(IMAGE_SYM_CLASS_EXTERNAL, 1, 8);
        let undefined = symbol(IMAGE_SYM_CLASS_EXTERNAL, 0, 0);
        let local = symbol(IMAGE_SYM_CLASS_STATIC, 1, 0);
        let plain = SymbolIndex::of(&[local, defined, Symbol::placeholder(), undefined]);
        assert_eq!(plain, SymbolIndex { externals: [1, 3].into(), weak: false, common: false });
        let common = SymbolIndex::of(&[symbol(IMAGE_SYM_CLASS_EXTERNAL, 0, 16)]);
        assert_eq!(common, SymbolIndex { externals: [0].into(), weak: false, common: true });
        let weak = SymbolIndex::of(&[symbol(IMAGE_SYM_CLASS_WEAK_EXTERNAL, 0, 0)]);
        assert_eq!(weak, SymbolIndex { externals: [].into(), weak: true, common: false });
    }

    #[test]
    fn families_cover_grouped_names() {
        let mut found = SectionFamilies::default();
        for name in [&b".text"[..], b".debug$S", b".idat", b".edata$x"] {
            found.insert(SectionFamilies::of(name));
        }
        assert_eq!(found, SectionFamilies::default());
        found.insert(SectionFamilies::of(b".idata$2"));
        assert!(found.contains(SectionFamilies::IDATA) && !found.contains(SectionFamilies::RSRC));
        assert!(SectionFamilies::of(b".didat$2").contains(SectionFamilies::IDATA));
        assert!(SectionFamilies::of(b".rsrc$01").contains(SectionFamilies::RSRC));
        assert!(SectionFamilies::of(b".edata").contains(SectionFamilies::EDATA));
    }
}
