//! What the external symbols of an object define, for the walk that collects sections.
use crate::Definition;
use anyhow::{Result, bail};
use bald_coff::CoffObject;
use bald_coff_index::External;
use bald_pe_comdat::Comdat;
use bald_pe_write_types::InputSectionRef;

/// What `external` of `object`, the one at `oi`, defines its name as, if at
/// all. A section that selection left out defines nothing, and neither does
/// the leader of a copy that another replaced. `wide` has the values of
/// absolute symbols that 32 bits may not hold.
#[inline(always)]
pub fn define(
    oi: usize,
    object: &CoffObject<'_>,
    external: &External,
    kept: &[bool],
    roles: &[Option<Comdat>],
    wide: &[u64],
) -> Result<Option<Definition>> {
    let index = external.index as usize;
    if let Some(si) = external.section() {
        if si >= kept.len() {
            bail!("COFF definition names a missing input section");
        }
        if !kept[si] {
            return Ok(None);
        }
        if let Some(role) = roles[si]
            && role.replaces(object, index)
        {
            return Ok(None);
        }
        return Ok(Some(Definition::Section(InputSectionRef::from_indices_unchecked(oi, si), external.value)));
    }
    if external.is_reference() {
        return Ok(None);
    }
    if external.section_number != -1 {
        // Absolute/common definitions stop an alternate-name chain.
        return Ok(Some(Definition::Common));
    }
    if index < wide.len() {
        return Ok(Some(Definition::Absolute(wide[index])));
    }
    Ok(Some(Definition::Absolute(u64::from(external.value))))
}
