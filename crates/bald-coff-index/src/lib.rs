//! What a COFF object holds, noted once, so that a pass over a link's objects
//! that looks for something rare reads only the objects with some of it.
//!
//! A Debug Clang link selects objects with 30 million symbol records and 12.7
//! million sections. A pass over every one of them takes 10-30 ms of 12
//! workers, and planning made a dozen to find a few import headers, weak
//! externals or COMMON symbols, most often none.

pub mod ahead;
pub mod comdats;
pub mod long_names;
pub mod raw_sections;
pub mod section_headers;
pub mod symbols;

use bald_coff_types::{
    IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, IMAGE_SYM_UNDEFINED, SectionHeader, Symbol,
};

/// What passes over a link's external symbols read of one. An object's lie
/// together, as they do not among its symbols, most of which are local.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct External {
    /// Its index in the symbol table.
    pub index: u32,
    pub value: u32,
    pub section_number: i32,
    pub sym_type: u16,
}

impl External {
    /// Whether it only refers to its name.
    pub fn is_reference(&self) -> bool {
        self.section_number == IMAGE_SYM_UNDEFINED && self.value == 0
    }
    /// The size of a COMMON symbol.
    pub fn common_size(&self) -> Option<u32> {
        (self.section_number == IMAGE_SYM_UNDEFINED && self.value != 0).then_some(self.value)
    }
    /// The section it is defined in, by index.
    pub fn section(&self) -> Option<usize> {
        usize::try_from(self.section_number).ok()?.checked_sub(1)
    }
}

/// An object's external symbols, and which rare kinds it has.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolIndex {
    /// The symbols of class EXTERNAL, in order.
    pub externals: Box<[External]>,
    /// The indices of the symbols of class WEAK_EXTERNAL, ascending.
    pub weaks: Box<[u32]>,
    /// The indices of the external symbols that only refer to a name, ascending.
    pub undefined: Box<[u32]>,
    /// Whether an external symbol is COMMON.
    pub common: bool,
    /// Whether a symbol of another class than EXTERNAL and WEAK_EXTERNAL is undefined.
    pub undefined_locals: bool,
    /// The indices of the symbols that `@feat.00` can be the name of: with it
    /// in the record, or with a name of its length in the string table.
    pub features: Box<[u32]>,
}

/// A [`SymbolIndex`] as an object's symbols are decoded, in order.
#[derive(Default)]
pub struct Indexer {
    externals: Vec<External>,
    weaks: Vec<u32>,
    undefined: Vec<u32>,
    features: Vec<u32>,
    common: bool,
    undefined_locals: bool,
}

impl Indexer {
    #[inline]
    pub fn note(&mut self, at: u32, symbol: &Symbol) {
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
            let Symbol { value, section_number, sym_type, .. } = *symbol;
            self.externals.push(External { index: at, value, section_number, sym_type });
            if symbol.section_number == IMAGE_SYM_UNDEFINED {
                if symbol.value == 0 {
                    self.undefined.push(at);
                } else {
                    self.common = true;
                }
            }
        } else if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            self.weaks.push(at);
        } else {
            // An auxiliary record's place holds a symbol of class zero.
            self.undefined_locals |= symbol.section_number == IMAGE_SYM_UNDEFINED && symbol.storage_class != 0;
        }
        if symbol.name_raw == *b"@feat.00"
            || symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE && symbol.long_name_offset().is_some()
        {
            self.features.push(at);
        }
    }

    pub fn finish(self) -> SymbolIndex {
        SymbolIndex {
            externals: self.externals.into(),
            weaks: self.weaks.into(),
            undefined: self.undefined.into(),
            features: self.features.into(),
            common: self.common,
            undefined_locals: self.undefined_locals,
        }
    }
}

impl SymbolIndex {
    pub fn of(symbols: impl IntoIterator<Item = Symbol>) -> Self {
        let mut index = Indexer::default();
        (0u32..).zip(symbols).for_each(|(at, symbol)| index.note(at, &symbol));
        index.finish()
    }

    /// The indices of the external and weak external symbols, ascending.
    pub fn named(&self) -> impl Iterator<Item = u32> + Clone + '_ {
        let (mut externals, mut weaks) = (&self.externals[..], &self.weaks[..]);
        std::iter::from_fn(move || match (externals.first(), weaks.first()) {
            (Some(external), weak) if weak.is_none_or(|&weak| external.index < weak) => {
                externals.split_off_first().map(|external| external.index)
            }
            _ => weaks.split_off_first().copied(),
        })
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

    /// `.tls` and every `.tls$N`.
    pub const TLS: Self = Self(16);
    /// A section with a size but no bytes in the file, whatever its name.
    pub const ZERO_BACKED: Self = Self(32);
    /// A COMDAT that may follow the function its name's `$` suffix names, as
    /// GNU's unwind fragments do: not code, nor CodeView.
    pub const FRAGMENT: Self = Self(64);
    pub const EH_FRAME: Self = Self(128);

    /// The family of a section called `name`; empty for most.
    pub fn of(name: &[u8]) -> Self {
        match name {
            [b'.', b'i', b'd', b'a', b't', b'a', ..] | [b'.', b'd', b'i', b'd', b'a', b't', ..] => Self::IDATA,
            b".edata" => Self::EDATA,
            [b'.', b'r', b's', b'r', b'c', ..] => Self::RSRC,
            [b'.', b't', b'l', b's', ..] => Self::TLS,
            b".eh_frame" => Self::EH_FRAME,
            b".llvm.call-graph-profile" => Self::CALL_GRAPH_PROFILE,
            _ => Self(0),
        }
    }

    /// [`Self::of`] `name` and, of its header and its bytes in the file,
    /// whether it is zero-backed.
    pub fn of_section(name: &[u8], header: &SectionHeader, bytes: &[u8]) -> Self {
        let mut families = Self::of(name);
        if bytes.is_empty() && header.size_of_raw_data.max(header.virtual_size) != 0 {
            families.insert(Self::ZERO_BACKED);
        }
        if header.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0
            && !name.starts_with(b".text$")
            && !name.starts_with(b".debug$")
            && name.contains(&b'$')
        {
            families.insert(Self::FRAGMENT);
        }
        families
    }

    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn contains(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}

/// A section's name kept in its header: up to eight bytes, ended by a NUL if shorter.
#[inline]
pub fn inline_name(name: &[u8; 8]) -> &[u8] {
    const ONES: u64 = u64::from_le_bytes([1; 8]);
    let raw = u64::from_le_bytes(*name);
    // The high bit of the first zero byte, and perhaps of later ones.
    let zeros = raw.wrapping_sub(ONES) & !raw & (ONES << 7);
    &name[..zeros.trailing_zeros() as usize / 8]
}

#[cfg(test)]
mod tests {
    use super::{External, SectionFamilies, SymbolIndex, inline_name};
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, Symbol};

    fn symbol(storage_class: u8, section_number: i32, value: u32) -> Symbol {
        Symbol { storage_class, section_number, value, ..Symbol::placeholder() }
    }

    #[test]
    fn index_lists_externals_and_notes_rare_kinds() {
        let defined = symbol(IMAGE_SYM_CLASS_EXTERNAL, 1, 8);
        let undefined = symbol(IMAGE_SYM_CLASS_EXTERNAL, 0, 0);
        let local = symbol(IMAGE_SYM_CLASS_STATIC, 1, 0);
        let plain = SymbolIndex::of([local, defined, Symbol::placeholder(), undefined]);
        let external = |index, value, section_number| External { index, value, section_number, sym_type: 0 };
        let externals = [external(1, 8, 1), external(3, 0, 0)];
        assert_eq!(plain, SymbolIndex { externals: externals.into(), undefined: [3].into(), ..Default::default() });
        assert_eq!(externals.map(|external| external.section()), [Some(0), None]);
        assert_eq!(externals.map(|external| external.is_reference()), [false, true]);
        let common = SymbolIndex::of([symbol(IMAGE_SYM_CLASS_EXTERNAL, 0, 16)]);
        let externals = [external(0, 16, 0)];
        assert_eq!(common, SymbolIndex { externals: externals.into(), common: true, ..Default::default() });
        assert_eq!(externals[0].common_size(), Some(16));
        let weak = SymbolIndex::of([symbol(IMAGE_SYM_CLASS_WEAK_EXTERNAL, 0, 0)]);
        assert_eq!(weak, SymbolIndex { weaks: [0].into(), ..Default::default() });
        let weak = |at| symbol(IMAGE_SYM_CLASS_WEAK_EXTERNAL, 0, at);
        let mixed = SymbolIndex::of([weak(0), defined, local, weak(3), weak(4), undefined, weak(6)]);
        assert_eq!(mixed.named().collect::<Vec<_>>(), [0, 1, 3, 4, 5, 6]);
        assert_eq!(plain.named().collect::<Vec<_>>(), [1, 3]);
        let named = |name_raw, section| Symbol { name_raw, ..symbol(IMAGE_SYM_CLASS_STATIC, section, 1) };
        let long = [0, 0, 0, 0, 9, 0, 0, 0];
        let features =
            SymbolIndex::of([named(*b"@feat.00", -1), named(*b"@comp.id", -1), named(long, -1), named(long, 1)]);
        assert_eq!(features, SymbolIndex { features: [0, 2].into(), ..Default::default() });
        assert!(SymbolIndex::of([symbol(IMAGE_SYM_CLASS_STATIC, 0, 0)]).undefined_locals);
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
    #[test]
    fn inline_names_end_at_the_first_nul_or_fill_the_field() {
        for (field, name) in [
            (*b".text\0\0\0", &b".text"[..]),
            (*b".debug$S", b".debug$S"),
            (*b"\0\0\0\0\0\0\0\0", b""),
            (*b"a\0\x01\x80\0\xffz\0", b"a"),
            (*b"\x80\x81\xff\x01\x01\x7f\0b", b"\x80\x81\xff\x01\x01\x7f"),
        ] {
            assert_eq!(inline_name(&field), name);
        }
    }
}
