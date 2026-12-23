//! Fields that hold less than the value they stand for, in the few cases
//! where the program or the user takes responsibility for them.
use crate::{RelocInput, add32};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_AMD64_REL32,
    IMAGE_REL_AMD64_REL32_5, IMAGE_REL_ARM64_ADDR32NB, IMAGE_REL_ARM64_REL32,
};
use bald_pe_output_field::Failure;

/// The distance from `extra` bytes past a 4-byte field to address zero.
#[inline]
fn to_null(input: &RelocInput, extra: u16) -> u64 {
    0u64.wrapping_sub(input.image_base).wrapping_sub(input.site_rva).wrapping_sub(4 + u64::from(extra))
}

/// Whether a refused relocation belongs to a direct call or jump to absolute
/// zero.
pub fn null_call(file: &[u8], input: &RelocInput) -> bool {
    if !input.target_absolute
        || input.target_rva != 0
        || input.machine != IMAGE_FILE_MACHINE_AMD64
        || input.rtype != IMAGE_REL_AMD64_REL32
        || input.field == 0
    {
        return false;
    }
    match file.get(input.field - 1) {
        Some(&opcode) => opcode == 0xe8 || opcode == 0xe9,
        None => false,
    }
}

/// Cut the distance of a [`null_call`] to its field. The caller has proved
/// that the program tests the weak function's address before the call.
pub fn write_null_call(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    add32(file, input.field, to_null(input, 0))
}

/// Preserve an unresolved RVA or LLD's truncated relative field in explicitly
/// requested inspection output. `Ok(false)` leaves the field alone. The caller
/// must prove that the target was missing under /FORCE:UNRESOLVED; a defined
/// absolute zero is not such a target.
pub fn apply_unresolved(file: &mut [u8], input: &RelocInput) -> Result<bool, Failure> {
    if !input.target_absolute || input.target_rva != 0 {
        return Ok(false);
    }
    let value = if input.machine == IMAGE_FILE_MACHINE_AMD64 {
        match input.rtype {
            IMAGE_REL_AMD64_ADDR32NB => 0u64.wrapping_sub(input.image_base),
            IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5 => to_null(input, input.rtype - IMAGE_REL_AMD64_REL32),
            _ => return Ok(false),
        }
    } else if input.machine == IMAGE_FILE_MACHINE_ARM64 {
        match input.rtype {
            IMAGE_REL_ARM64_ADDR32NB => 0u64.wrapping_sub(input.image_base),
            IMAGE_REL_ARM64_REL32 => to_null(input, 0),
            _ => return Ok(false),
        }
    } else {
        return Ok(false);
    };
    add32(file, input.field, value)?;
    Ok(true)
}
