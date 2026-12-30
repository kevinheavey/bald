//! The relocated fields of one section, in order.

use crate::{Fast, apply_fast};
use bald_coff_types::Reloc;

/// What fields need beyond their own bytes. `S` is what changes from one to the
/// next, and `E` the error of a field that cannot be written.
pub trait Steps<S, E> {
    /// What the relocation's symbol and type decide, by a number for
    /// [`Self::short`] and [`Self::apply`]. It is valid until the section ends.
    fn find(&self, state: &mut S, reloc: Reloc) -> Result<usize, E>;

    /// The short form, if that is all there is to do.
    fn short(&self, state: &S, at: usize) -> Fast;

    /// Do all that the relocation asks for, and record the base relocation
    /// that the field needs. `at` is from [`Self::find`], `index` the number
    /// of the relocation in the section, and `site` the address of the field.
    #[expect(clippy::too_many_arguments, reason = "the section's state, its bytes and one relocation")]
    fn apply(
        &self,
        state: &mut S,
        file: &mut [u8],
        index: usize,
        reloc: Reloc,
        site: u64,
        at: usize,
        base_relocations: &mut Vec<(u64, u16)>,
    ) -> Result<(), E>;

    /// The error of a site beyond the address space.
    fn overflow() -> E;
}

/// The number of a relocation's pair of symbol and type. Runs of one pair are
/// common, since DWARF fields name one section symbol.
#[inline(always)]
fn number<E, S, T: Steps<S, E>>(
    steps: &T,
    state: &mut S,
    last: &mut Option<((u32, u16), usize)>,
    reloc: Reloc,
) -> Result<usize, E> {
    let pair = (reloc.symbol.get(), reloc.rtype);
    if let Some((previous, at)) = *last
        && previous == pair
    {
        return Ok(at);
    }
    let at = steps.find(state, reloc)?;
    *last = Some((pair, at));
    Ok(at)
}

/// Write the fields of a section at `rva`, which `file` holds, and record the
/// base relocations that they need.
#[inline(always)]
pub fn apply_fields<E, S, T: Steps<S, E>, R: Iterator<Item = Reloc>>(
    steps: &T,
    state: &mut S,
    file: &mut [u8],
    relocs: R,
    rva: u64,
    base_relocations: &mut Vec<(u64, u16)>,
) -> Result<(), E> {
    let mut last = None;
    for (index, reloc) in relocs.enumerate() {
        let at = number(steps, state, &mut last, reloc)?;
        // Not before: `find` is long, and has uses for the registers.
        let Some(site) = rva.checked_add(u64::from(reloc.virtual_address)) else { return Err(T::overflow()) };
        if !apply_fast(steps.short(state, at), file, reloc.virtual_address as usize, site, base_relocations) {
            steps.apply(state, file, index, reloc, site, at, base_relocations)?;
        }
    }
    Ok(())
}
