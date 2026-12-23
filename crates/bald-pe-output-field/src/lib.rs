//! Fields and instructions that the PE writer puts in its output, without
//! diagnostics or allocation, so that Lean can prove them
//! (`verification/aeneas/PeReloc*.lean`). `bald-pe-reloc-field` computes what
//! relocations store in them.
#![forbid(unsafe_code)]

pub mod discarded;
pub mod thunk;

pub const BASED_LOW: u16 = 2;
pub const BASED_HIGHLOW: u16 = 3;
pub const BASED_DIR64: u16 = 10;

/// Why a relocation was refused. The output and the base relocations are
/// then as they were.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Failure {
    /// This many bytes at the field do not lie in the output.
    Outside(usize),
    /// The value does not fit its field.
    Overflow(i128),
    /// The distance or offset is not a multiple of the field's unit.
    Misaligned(i64),
    /// The target has no section.
    NoSection,
    /// The target's section offset exceeds 32 bits.
    SectionOffset(u64),
    /// The loader cannot move an address this narrow.
    NotMovable,
    Unsupported,
}

/// Bind an output field. The relocation offset is untrusted and may point
/// past the image.
#[inline(always)]
pub fn output_field<const N: usize>(file: &mut [u8], offset: usize) -> Result<&mut [u8; N], Failure> {
    let Some(tail) = file.get_mut(offset..) else { return Err(Failure::Outside(N)) };
    match tail.first_chunk_mut::<N>() {
        Some(field) => Ok(field),
        None => Err(Failure::Outside(N)),
    }
}

#[inline]
pub fn write_checked_i32(field: &mut [u8; 4], value: i128) -> Result<(), Failure> {
    if !(-(1i128 << 31)..1i128 << 31).contains(&value) {
        return Err(Failure::Overflow(value));
    }
    *field = (value as i32).to_le_bytes();
    Ok(())
}

/// Store a word that is read back either as signed or as unsigned.
#[inline]
pub fn write_checked_u32(field: &mut [u8; 4], value: i128) -> Result<(), Failure> {
    if !(-(1i128 << 31)..1i128 << 32).contains(&value) {
        return Err(Failure::Overflow(value));
    }
    *field = (value as u32).to_le_bytes();
    Ok(())
}

/// Whether `value` fits `bits` bits in two's complement.
#[inline]
pub fn fits_signed(value: i64, bits: u32) -> bool {
    let limit = 1i64 << (bits - 1);
    (-limit..limit).contains(&value)
}
