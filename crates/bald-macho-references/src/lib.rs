//! What an object's relocations refer to, noted once while they are parsed.
//!
//! A large C++ link has millions of relocations, and several passes used to
//! read them all to answer the same questions: which symbols anything names,
//! which of them other than by a branch, and which sections hold pointers.
//! The answers here are for the object as parsed. They say too much, never too
//! little: an object or a section they do not cover may refer to anything.

use bald_macho_types::{
    ARM64_RELOC_ADDEND, ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_BRANCH26, ARM64_RELOC_UNSIGNED, CPU_TYPE_ARM64,
    CPU_TYPE_X86_64, RelocationInfo, X86_64_RELOC_BRANCH,
};

/// Outside unwind records and debug information, a relocation names it.
const NAMED: u8 = 1;
/// So does one that is not a branch, which can observe its address.
const OBSERVED: u8 = 2;

/// What a section's references mean for what they name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Holder {
    /// Unwind records and debug information describe what they name.
    Describes,
    /// An address-significance table names it, but compares nothing.
    Lists,
    Ordinary,
}

impl Holder {
    /// The kind of the section with these names.
    pub fn of(segment: &str, section: &str) -> Self {
        match (segment, section) {
            ("__DWARF", _) | (_, "__compact_unwind" | "__eh_frame") => Self::Describes,
            ("__DATA", "__llvm_addrsig") => Self::Lists,
            _ => Self::Ordinary,
        }
    }
}

/// The references of one object, indexed as it was parsed.
#[derive(Default)]
pub struct References {
    /// `NAMED` and `OBSERVED` for each symbol.
    symbols: Vec<u8>,
    /// Whether each section has a pointer relocation.
    pointers: Vec<bool>,
    /// Whether an ordinary section or a list names a section, not a symbol.
    to_sections: bool,
    /// The relocation types that are a branch, an addend and a pointer.
    types: [u16; 3],
}

impl References {
    /// Nothing noted yet for an object with `symbols` symbols. Nothing is
    /// known of 32-bit ARM objects, whose relocations name addresses too, or
    /// of an object without sections, which the linker fills itself.
    pub fn new(cputype: i32, symbols: usize, sections: usize) -> Self {
        let pointer = 1 << ARM64_RELOC_UNSIGNED;
        let types = match cputype {
            CPU_TYPE_ARM64 => {
                [1 << ARM64_RELOC_BRANCH26, 1 << ARM64_RELOC_ADDEND, pointer | 1 << ARM64_RELOC_AUTHENTICATED_POINTER]
            }
            CPU_TYPE_X86_64 => [1 << X86_64_RELOC_BRANCH, 0, pointer],
            _ => return Self::default(),
        };
        if sections == 0 {
            return Self::default();
        }
        Self { symbols: vec![0; symbols], pointers: Vec::with_capacity(sections), to_sections: false, types }
    }

    /// Note the relocations of the next section. Their symbol numbers are
    /// in range.
    pub fn note(&mut self, holder: Holder, relocations: &[RelocationInfo]) {
        if !self.known() {
            return;
        }
        let [branch, addend, pointer] = self.types;
        let mut seen = 0u16;
        for relocation in relocations {
            let kind = 1u16 << relocation.r_type();
            seen |= kind;
            if holder == Holder::Describes || kind & addend != 0 {
                continue;
            }
            if relocation.is_extern() {
                let observed = holder == Holder::Ordinary && kind & branch == 0;
                self.symbols[relocation.symbolnum() as usize] |= NAMED | if observed { OBSERVED } else { 0 };
            } else {
                self.to_sections = true;
            }
        }
        // Unwind records gain relocations after parsing.
        self.pointers.push(holder == Holder::Describes || seen & pointer != 0);
    }

    fn known(&self) -> bool {
        self.types != [0; 3]
    }

    /// Whether every reference outside unwind records and debug information
    /// is to a symbol. When not, `named` and `observed` miss some.
    #[inline]
    pub fn only_to_symbols(&self) -> bool {
        self.known() && !self.to_sections
    }

    /// Whether anything but unwind records and debug information names the symbol.
    #[inline]
    pub fn named(&self, symbol: usize) -> bool {
        self.symbols.get(symbol).is_none_or(|bits| bits & NAMED != 0)
    }

    /// Whether the program can observe the symbol's address.
    #[inline]
    pub fn observed(&self, symbol: usize) -> bool {
        self.symbols.get(symbol).is_none_or(|bits| bits & OBSERVED != 0)
    }

    /// Whether the section with this number may hold a pointer.
    #[inline]
    pub fn has_pointers(&self, section: usize) -> bool {
        self.pointers.get(section).copied().unwrap_or(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_types::CPU_TYPE_ARM;

    fn relocation(kind: u8, external: bool, number: u32) -> RelocationInfo {
        RelocationInfo { r_address: 0, r_info: number | u32::from(external) << 27 | u32::from(kind) << 28 }
    }

    #[test]
    fn notes_who_names_each_symbol_and_how() {
        let mut references = References::new(CPU_TYPE_ARM64, 5, 4);
        // The addend's number is not a symbol.
        references.note(
            Holder::Ordinary,
            &[
                relocation(ARM64_RELOC_BRANCH26, true, 0),
                relocation(ARM64_RELOC_ADDEND, false, 4),
                relocation(3, true, 1),
            ],
        );
        references.note(Holder::Lists, &[relocation(ARM64_RELOC_UNSIGNED, true, 2)]);
        references.note(Holder::Describes, &[relocation(3, true, 3), relocation(3, false, 1)]);
        let row = |f: &dyn Fn(usize) -> bool| (0..6).map(f).collect::<Vec<_>>();
        assert_eq!(row(&|symbol| references.named(symbol)), [true, true, true, false, false, true]);
        assert_eq!(row(&|symbol| references.observed(symbol)), [false, true, false, false, false, true]);
        assert!(references.only_to_symbols());
        assert_eq!(
            (0..4).map(|section| references.has_pointers(section)).collect::<Vec<_>>(),
            [false, true, true, true]
        );
        references.note(Holder::Ordinary, &[relocation(3, false, 1)]);
        assert!(!references.only_to_symbols());
        assert!(!references.has_pointers(3));
    }

    #[test]
    fn an_object_it_does_not_cover_may_refer_to_anything() {
        for mut references in [References::new(CPU_TYPE_ARM, 1, 1), References::new(CPU_TYPE_ARM64, 0, 0)] {
            references.note(Holder::Ordinary, &[relocation(0, true, 0)]);
            assert!(!references.only_to_symbols());
            assert!(references.named(0) && references.observed(0) && references.has_pointers(0));
        }
    }
}
