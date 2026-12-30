//! All relocations of a section, in the order of its table.
use crate::difference::{self, Ends};
use crate::{Failure, Fixup, Names, arm64, x86_64};
use bald_macho_read::pairs::{PairedRelocation, Pairing};
use bald_macho_types::RelocationInfo;

/// What the relocations of a section need of the link.
pub trait Link<N, E>: Copy {
    /// Refuses a relocation that cannot name what it names.
    fn check(self, reloc: RelocationInfo) -> Result<(), E>;
    /// The ends of a difference.
    fn ends(self, from: RelocationInfo, to: RelocationInfo) -> Result<Ends, E>;
    /// Where the symbol of the second half plus `addend` went, if not
    /// `addend` past the symbol.
    fn apart(self, from: RelocationInfo, to: RelocationInfo, addend: i64) -> Option<i128>;
    /// What the second half of a difference names.
    fn second(self, to: RelocationInfo) -> N;
    /// A SUBTRACTOR without the entry after it.
    fn unpaired(self) -> E;
    /// Say why a relocation at `place` was refused, or leave that for later.
    /// Without a place it is a difference.
    fn refuse(self, out: &mut [u8], reloc: RelocationInfo, place: Option<u64>, failure: Failure<E>) -> Result<(), E>;
}

/// The same for what changes from one relocation to the next.
pub trait Sites<N, E> {
    /// What a relocation names.
    fn site(&mut self, reloc: RelocationInfo) -> N;
    /// Where the branch with this index, at `place`, goes instead of to
    /// `target`: there too, or to a thunk.
    fn route(&mut self, index: usize, place: u64, target: u64) -> Result<u64, E>;
}

/// The section's addresses.
#[derive(Clone, Copy)]
pub struct Place {
    pub output: u64,
    /// In the object file.
    pub input: u64,
}

impl Place {
    #[inline(always)]
    fn fixup(self, reloc: RelocationInfo, addend: i64) -> Fixup {
        Fixup {
            kind: reloc.r_type(),
            width: reloc.field_width(),
            at: reloc.r_address as usize,
            addend,
            place: self.output + reloc.r_address as u64,
            input: self.input.wrapping_add(reloc.r_address as u64),
        }
    }
}

/// Relocate a section, whose output bytes are `out`. A pair's pseudo-entry
/// (ADDEND, SUBTRACTOR) comes before its partner in the table, not by address,
/// so they are taken in its order.
#[inline(always)]
pub fn apply<const ARM64: bool, E, N: Names<Error = E>, L: Link<N, E>, S: Sites<N, E>>(
    out: &mut [u8],
    link: L,
    sites: &mut S,
    relocs: impl Iterator<Item = PairedRelocation>,
    place: Place,
) -> Result<(), E> {
    for paired in relocs {
        let PairedRelocation { index, reloc, .. } = paired;
        // Only arm64 has such entries.
        let addend = if ARM64 { paired.addend() } else { 0 };
        match paired.pairing {
            Pairing::Single => single::<ARM64, E, N, L, S>(out, link, sites, index, reloc, addend, place)?,
            Pairing::Subtrahend(to) => pair(out, link, reloc, to, addend)?,
            // Applied with its SUBTRACTOR.
            Pairing::Minuend => {}
        }
    }
    Ok(())
}

#[inline(always)]
fn single<const ARM64: bool, E, N: Names<Error = E>, L: Link<N, E>, S: Sites<N, E>>(
    out: &mut [u8],
    link: L,
    sites: &mut S,
    index: usize,
    reloc: RelocationInfo,
    addend: i64,
    place: Place,
) -> Result<(), E> {
    link.check(reloc)?;
    let names = sites.site(reloc);
    let fixup = place.fixup(reloc, addend);
    let done = if ARM64 { arm64::apply(out, fixup, &names, index, sites) } else { x86_64::apply(out, fixup, &names) };
    match done {
        Ok(()) => Ok(()),
        Err(failure) => link.refuse(out, reloc, Some(fixup.place), failure),
    }
}

/// Store the difference that the SUBTRACTOR `from` and the UNSIGNED `to`
/// state, which has its addend in the field.
#[inline(never)]
fn pair<E, N: Names<Error = E>, L: Link<N, E>>(
    out: &mut [u8],
    link: L,
    from: RelocationInfo,
    to: Option<RelocationInfo>,
    addend: i64,
) -> Result<(), E> {
    let Some(to) = to else { return Err(link.unpaired()) };
    let ends = link.ends(from, to)?;
    let names = link.second(to);
    match difference::store(out, link, from, to, ends, addend, &names) {
        Ok(()) => Ok(()),
        Err(failure) => link.refuse(out, from, None, failure),
    }
}
