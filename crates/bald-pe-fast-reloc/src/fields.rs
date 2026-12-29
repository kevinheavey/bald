//! The relocated fields of one section, in order.

use crate::{Fast, apply_fast};
use bald_coff_types::Reloc;

/// What fields need beyond their own bytes. `E` is the error of a field that
/// cannot be written.
pub trait Steps<E> {
    /// What the relocation's symbol and type decide, by a number for
    /// [`Self::short`] and [`Self::apply`].
    fn find(&mut self, reloc: Reloc) -> Result<usize, E>;

    /// The short form, if that is all there is to do.
    fn short(&self, at: usize) -> Fast;

    /// Do all that the relocation asks for, and record the base relocation
    /// that the field needs. `at` is from [`Self::find`], `index` the number
    /// of the relocation in the section, and `site` the address of the field.
    fn apply(
        &mut self,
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

/// Write the fields of a section at `rva`, which `file` holds, and record the
/// base relocations that they need.
#[inline(always)]
pub fn apply_fields<E, S: Steps<E>, R: Iterator<Item = Reloc>>(
    steps: &mut S,
    file: &mut [u8],
    relocs: R,
    rva: u64,
    base_relocations: &mut Vec<(u64, u16)>,
) -> Result<(), E> {
    for (index, reloc) in relocs.enumerate() {
        let at = steps.find(reloc)?;
        // Not before: `find` is long, and has uses for the registers.
        let Some(site) = rva.checked_add(u64::from(reloc.virtual_address)) else { return Err(S::overflow()) };
        if !apply_fast(steps.short(at), file, reloc.virtual_address as usize, site, base_relocations) {
            steps.apply(file, index, reloc, site, at, base_relocations)?;
        }
    }
    Ok(())
}
