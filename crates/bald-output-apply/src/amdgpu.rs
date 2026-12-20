use anyhow::Result;
use bald_elf_amdgpu::{
    Expr, R_AMDGPU_ABS32_HI, R_AMDGPU_GOTPCREL32_HI, R_AMDGPU_REL16, R_AMDGPU_REL32_HI, expression, width,
};
use bald_output_apply_types::site::{GotSlot, Site};

/// The place is the relocation field, including for literal words embedded
/// in instructions. Split fields each have their own place and addend.
#[inline]
pub(super) fn apply(dst: &mut [u8], site: Site<'_, '_>, place: i64, err: &dyn Fn(&str) -> anyhow::Error) -> Result<()> {
    let kind = site.rela.rtype();
    let value = match expression(kind) {
        Some(Expr::Absolute) => site.symbol,
        Some(Expr::Pc) => site.symbol.wrapping_sub(place),
        Some(Expr::GotPc) => (site.got_slot(GotSlot::Addr)? as i64).wrapping_sub(place),
        None => return Err(err("is not a static AMDGPU relocation")),
    }
    .wrapping_add(site.addend);
    let value = match kind {
        R_AMDGPU_REL16 => {
            // A scalar branch counts dwords from the next instruction.
            let delta = value.wrapping_sub(4);
            if delta & 3 != 0 {
                return Err(err("branch target is not 4-byte aligned"));
            }
            i16::try_from(delta >> 2).map_err(|_| err("branch target is out of range"))? as i64
        }
        R_AMDGPU_REL32_HI | R_AMDGPU_GOTPCREL32_HI | R_AMDGPU_ABS32_HI => value >> 32,
        _ => value,
    };
    let size = width(kind);
    let field = dst.get_mut(..size).ok_or_else(|| err("has out-of-bounds offset"))?;
    field.copy_from_slice(&value.to_le_bytes()[..size]);
    Ok(())
}
