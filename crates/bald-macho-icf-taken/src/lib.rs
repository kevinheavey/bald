//! Deduplication: which functions' addresses the program can observe, read
//! from the relocations as ld64 reads them.
//!
//! A branch observes nothing. Any other reference (`adrp`, a GOT load, a
//! pointer in data) may be compared with another function's address, so
//! the function it names keeps an address of its own. An auto-hidden weak
//! name (`.weak_def_can_be_hidden`) is exempt: compilers use it for a
//! function whose address does not matter, such as a virtual method. As in
//! ld64, one copy of a name that is not auto-hidden, or is private extern
//! too, ends the exemption for every copy.
//!
//! A Swift function is exempt too, since Swift promises none an address of
//! its own, but not an `@objc` thunk, which Objective-C method lists name.

use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

use bald_macho_ids::{InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::{
    ARM64_RELOC_ADDEND, ARM64_RELOC_BRANCH26, CPU_TYPE_X86_64, N_WEAK_REF, Nlist64, RelocationInfo, SectionKind,
    Segment, X86_64_RELOC_BRANCH,
};
use rayon::prelude::*;

/// Something other than a branch refers to the name.
const REFERENCED: u8 = 1;
/// Some definition of the name is neither auto-hidden nor a Swift function.
const COMPARED: u8 = 2;

/// An atom referred to through a label or its section, naming no symbol.
const THROUGH_LABEL: u8 = 1;
/// An atom referred to through a local symbol.
const THROUGH_SYMBOL: u8 = 2;

/// What one object notes: bits for the names it refers to or defines, and
/// for each of its atoms.
type Noted = (Vec<(NameId, u8)>, Vec<u8>);

/// What refers to each function other than by branching to it.
pub struct Taken {
    /// `REFERENCED | COMPARED`, by name.
    names: Vec<AtomicU8>,
    /// `THROUGH_LABEL | THROUGH_SYMBOL`, by object and atom.
    atoms: Vec<Vec<u8>>,
}

impl Taken {
    /// Whether the address of the external `name` may be compared.
    #[inline]
    pub fn name(&self, name: NameId) -> bool {
        self.names.get(name.index()).is_some_and(|bits| bits.load(Relaxed) == REFERENCED | COMPARED)
    }

    /// Whether the address of a function named only by private symbols, none
    /// of them [taken](Self::name), may still be compared: `exempt` when
    /// one of its names is [exempt](Self::exempt).
    #[inline]
    pub fn atom(&self, object: ObjectId, atom: usize, exempt: bool) -> bool {
        let bits = self.atoms[object.index()][atom];
        bits & THROUGH_SYMBOL != 0 || bits & THROUGH_LABEL != 0 && !exempt
    }

    /// Whether the address of a function called `name` never matters.
    #[inline]
    pub fn exempt(&self, name: NameId) -> bool {
        self.names.get(name.index()).is_none_or(|bits| bits.load(Relaxed) & COMPARED == 0)
    }
}

/// Whether `section`'s references stay inside the image's metadata: unwind
/// records, debug information and address-significance tables describe a
/// function without letting the program compare its address.
fn describes(section: &MachoSection) -> bool {
    section.is_section(SectionKind::CompactUnwind)
        || section.is_section(SectionKind::EhFrame)
        || section.in_segment(Segment::Dwarf)
        || section.is_addrsig()
}

/// Whether `r` names no address the program can compare: a branch's
/// target, or an addend.
fn unobserved(object: &MachoObject, r: &RelocationInfo) -> bool {
    if object.cputype == CPU_TYPE_X86_64 {
        r.r_type() == X86_64_RELOC_BRANCH
    } else {
        matches!(r.r_type(), ARM64_RELOC_BRANCH26 | ARM64_RELOC_ADDEND)
    }
}

/// Whether `symbol` is a definition the link may hide
/// (`.weak_def_can_be_hidden`).
#[inline]
pub fn auto_hidden(symbol: &Nlist64) -> bool {
    symbol.is_weak_def() && symbol.n_desc & N_WEAK_REF != 0
}

/// Whether `name` is one Swift mangled for something other than an `@objc`
/// thunk.
fn is_swift(name: &[u8]) -> bool {
    name.starts_with(b"_$s") && !name.ends_with(b"To")
}

/// Reads every relocation of `objects`.
pub fn find(par: &bald_par::Par, objects: &[MachoObject], object_names: &ObjectNames) -> Taken {
    // Each object's rows only read that object: the names it refers to or
    // defines, then its atoms.
    let rows: Vec<Noted> = (par.iter(objects).enumerate()).map(|(oi, object)| scan(object, oi, object_names)).collect();
    let count = (par.iter(&rows))
        .filter_map(|(names, _)| names.iter().map(|(name, _)| name.index() + 1).max())
        .max()
        .unwrap_or(0);
    let names: Vec<AtomicU8> = (0..count).map(|_| AtomicU8::new(0)).collect();
    let atoms = (par.into_iter(rows))
        .map(|(noted, atoms)| {
            for (name, bits) in noted {
                names[name.index()].fetch_or(bits, Relaxed);
            }
            atoms
        })
        .collect();
    Taken { names, atoms }
}

fn scan(object: &MachoObject, oi: usize, object_names: &ObjectNames) -> Noted {
    let mut atoms = vec![0u8; object.sections.len()];
    // Most objects refer to nothing but symbols, and parsing noted those.
    let noted = object.references.only_to_symbols();
    let mut symbols = if noted {
        (0..object.symbols.len()).map(|symbol| u8::from(object.references.observed(symbol)) * REFERENCED).collect()
    } else {
        vec![0u8; object.symbols.len()]
    };
    let sections = if noted { &[] } else { object.sections.as_slice() };
    for section in sections.iter().filter(|section| !describes(section)) {
        for r in section.relocs.iter().filter(|r| !unobserved(object, r)) {
            if r.is_extern() {
                if let Some(bits) = symbols.get_mut(r.symbolnum() as usize) {
                    *bits = REFERENCED;
                }
            } else if let Some(bits) =
                InputSectionId::from_macho_ordinal(r.symbolnum()).and_then(|id| atoms.get_mut(id.index()))
            {
                *bits |= THROUGH_LABEL;
            }
        }
    }
    let mut names = Vec::new();
    for (index, (symbol, mut bits)) in object.symbols.iter().zip(symbols).enumerate() {
        if symbol.is_stab() {
            continue;
        }
        if symbol.is_ext() {
            if symbol.is_defined_sect()
                && (symbol.is_private_ext() || !auto_hidden(symbol))
                && !is_swift(object.sym_name(symbol))
            {
                bits |= COMPARED;
            }
            if bits != 0 {
                let id = InputSymbolId::new(ObjectId::from_usize_unchecked(oi), SymbolId::from_usize_unchecked(index));
                names.push((object_names.get(id), bits));
            }
        } else if bits != 0 && symbol.is_defined_sect() {
            let name = object.sym_name(symbol);
            if is_swift(name) {
                continue;
            }
            let label = name.starts_with(b"l");
            if let Some(atom) = object.sym_sect.get(index).and_then(|atom| atoms.get_mut(atom.index())) {
                *atom |= if label { THROUGH_LABEL } else { THROUGH_SYMBOL };
            }
        }
    }
    (names, atoms)
}
