//! A section's relocation stream with its pseudo-entries folded in.
//!
//! An `ARM64_RELOC_ADDEND` is no relocation of its own: it carries the
//! explicit addend of the entry after it, in the field a section-based
//! relocation uses for its section. A `*_RELOC_SUBTRACTOR` is the first
//! half of a symbol difference whose second half, the minuend, is the next
//! entry. Input validation guarantees both partners exist and that an
//! ADDEND is never followed by another. On 32-bit ARM the order flips: a
//! SECTDIFF or HALF entry leads and its `ARM_RELOC_PAIR` follows, carrying
//! the subtrahend in its scattered value.

use bald_macho_types::{
    ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_SECTDIFF, ARM64_RELOC_ADDEND,
    ARM64_RELOC_SUBTRACTOR, CPU_TYPE_ARM, CPU_TYPE_ARM64, CPU_TYPE_X86_64, RelocationInfo, X86_64_RELOC_SUBTRACTOR,
};

/// Where an entry stands in a symbol-difference pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pairing {
    Single,
    /// A SUBTRACTOR entry, with the minuend after it if there is one.
    Subtrahend(Option<RelocationInfo>),
    /// The entry after a SUBTRACTOR.
    Minuend,
}

/// An explicit `ARM64_RELOC_ADDEND`: where it sits and what it carries.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExplicitAddend {
    pub index: usize,
    pub value: i64,
}

/// One relocation entry, other than an `ARM64_RELOC_ADDEND`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PairedRelocation {
    /// The entry's position in the section's relocation array.
    pub index: usize,
    pub reloc: RelocationInfo,
    /// The `ARM64_RELOC_ADDEND` just before this entry, if any. An explicit
    /// zero addend is `Some`: callers that care tell it from none.
    pub explicit_addend: Option<ExplicitAddend>,
    pub pairing: Pairing,
}

impl PairedRelocation {
    /// The explicit addend, zero when there is none.
    pub fn addend(&self) -> i64 {
        self.explicit_addend.map_or(0, |addend| addend.value)
    }
}

/// Iterate `relocs` in file order, folding each `ARM64_RELOC_ADDEND` into
/// the entry after it and marking SUBTRACTOR pairs.
pub fn paired_relocations(relocs: &[RelocationInfo], cputype: i32) -> PairedRelocations<'_> {
    let dialect = match cputype {
        CPU_TYPE_ARM64 => Dialect::Arm64,
        CPU_TYPE_ARM => Dialect::Arm,
        CPU_TYPE_X86_64 => Dialect::X86_64,
        _ => Dialect::Other,
    };
    PairedRelocations { relocs, next: 0, dialect, after_subtractor: false }
}

/// Each of `relocs` but the `ARM64_RELOC_ADDEND` entries, with its index:
/// `paired_relocations` for a reader of targets alone, which it lets scan
/// several times as fast.
#[inline]
pub fn targets(relocs: &[RelocationInfo], cputype: i32) -> impl Iterator<Item = (usize, RelocationInfo)> + '_ {
    let addend = if cputype == CPU_TYPE_ARM64 { ARM64_RELOC_ADDEND } else { u8::MAX };
    relocs.iter().copied().enumerate().filter(move |(_, reloc)| reloc.r_type() != addend)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Dialect {
    Arm64,
    Arm,
    X86_64,
    // Preserve the raw reader's fallback for unrecognized CPU types.
    Other,
}

#[derive(Clone, Debug)]
pub struct PairedRelocations<'a> {
    relocs: &'a [RelocationInfo],
    next: usize,
    dialect: Dialect,
    after_subtractor: bool,
}

/// The first entry at or after `from` that is not an ADDEND: the minuend of
/// the SUBTRACTOR just before `from`. Kept out of line, and off the
/// iterator's address, so that every caller's loop keeps its cursor in
/// registers: pairs are rare.
#[inline(never)]
fn minuend(relocs: &[RelocationInfo], from: usize, arm64: bool) -> Option<RelocationInfo> {
    relocs.get(from..)?.iter().copied().find(|reloc| !(arm64 && reloc.r_type() == ARM64_RELOC_ADDEND))
}

impl Iterator for PairedRelocations<'_> {
    type Item = PairedRelocation;

    #[inline]
    fn next(&mut self) -> Option<PairedRelocation> {
        let arm64 = self.dialect == Dialect::Arm64;
        let mut explicit_addend = None;
        let (index, reloc) = loop {
            let index = self.next;
            let reloc = *self.relocs.get(index)?;
            self.next = index + 1;
            if arm64 && reloc.r_type() == ARM64_RELOC_ADDEND {
                explicit_addend = Some(ExplicitAddend { index, value: reloc.arm64_addend() });
                continue;
            }
            break (index, reloc);
        };
        let first_half = match self.dialect {
            Dialect::Arm => matches!(
                reloc.r_type(),
                ARM_RELOC_SECTDIFF | ARM_RELOC_LOCAL_SECTDIFF | ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF
            ),
            Dialect::X86_64 => reloc.r_type() == X86_64_RELOC_SUBTRACTOR,
            Dialect::Arm64 | Dialect::Other => reloc.r_type() == ARM64_RELOC_SUBTRACTOR,
        };
        let pairing = if std::mem::take(&mut self.after_subtractor) {
            Pairing::Minuend
        } else if first_half {
            self.after_subtractor = true;
            Pairing::Subtrahend(minuend(self.relocs, self.next, arm64))
        } else {
            Pairing::Single
        };
        Some(PairedRelocation { index, reloc, explicit_addend, pairing })
    }
}
