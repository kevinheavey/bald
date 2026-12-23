//! BFD's narrow COFF fields, which the Microsoft drivers reject.
use crate::RelocInput;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_I386};
use bald_pe_output_field::{BASED_HIGHLOW, BASED_LOW, Failure, output_field};

/// The signed number in `width` bytes.
#[inline]
fn read_signed(file: &[u8], at: usize, width: usize) -> Result<i64, Failure> {
    let Some(tail) = file.get(at..) else { return Err(Failure::Outside(width)) };
    if tail.len() < width {
        return Err(Failure::Outside(width));
    }
    Ok(match width {
        1 => i64::from(tail[0] as i8),
        2 => i64::from(i16::from_le_bytes([tail[0], tail[1]])),
        _ => i64::from(i32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]])),
    })
}

/// Store the low `width` bytes of `value`.
#[inline]
fn write_low(file: &mut [u8], at: usize, width: usize, value: i128) -> Result<(), Failure> {
    if width == 1 {
        let output = output_field::<1>(file, at)?;
        *output = (value as u8).to_le_bytes();
        return Ok(());
    }
    if width == 2 {
        let output = output_field::<2>(file, at)?;
        *output = (value as u16).to_le_bytes();
        return Ok(());
    }
    let output = output_field::<4>(file, at)?;
    *output = (value as u32).to_le_bytes();
    Ok(())
}

/// The width of a narrow field and whether it is relative to its site.
#[inline]
fn form(rtype: u16, i386: bool) -> Option<(usize, bool)> {
    match rtype {
        0x0f => Some((1, false)),
        0x10 => Some((2, false)),
        0x11 => Some((4, false)),
        0x12 => Some((1, true)),
        0x13 => Some((2, true)),
        // i386 uses 0x14 for ordinary REL32, which wraps in the 32-bit address space.
        0x14 if !i386 => Some((4, true)),
        _ => None,
    }
}

/// What the relocation adds to its addend. Both COFF x86 backends bias all
/// PC-relative howtos by four, including their byte/word forms. Gas supplies
/// the field-width addend.
#[inline]
fn distance(input: &RelocInput, relative: bool) -> i128 {
    let base = i128::from(input.image_base);
    let target =
        if input.target_absolute { i128::from(input.target_rva as i64) } else { base + i128::from(input.target_rva) };
    if relative { target - base - i128::from(input.site_rva) - 4 } else { target }
}

/// Whether the bits outside the field repeat its sign, or for an address are
/// all equal.
#[inline]
fn fits(value: i128, width: usize, relative: bool) -> bool {
    let limit = match width {
        1 => 1i128 << 8,
        2 => 1i128 << 16,
        _ => 1i128 << 32,
    };
    let limit = if relative { limit / 2 } else { limit };
    (-limit..limit).contains(&value)
}

/// The new contents of the field, if it can hold them and, unless the image
/// is fixed, the loader can move them.
#[inline]
fn checked(input: &RelocInput, addend: i64, width: usize, relative: bool, fixed: bool) -> Result<i128, Failure> {
    let value = distance(input, relative) + i128::from(addend);
    // An i386 address wraps in the 32-bit address space, as for DIR32.
    let wraps = width == 4 && input.machine == IMAGE_FILE_MACHINE_I386;
    if !wraps && !fits(value, width, relative) {
        return Err(Failure::Overflow(value));
    }
    if width == 1 && !fixed && !relative && !input.target_absolute {
        return Err(Failure::NotMovable);
    }
    Ok(value)
}

/// Record that the loader moves the address in a field of `width` bytes.
#[inline]
fn move_address(base_relocs: &mut Vec<(u64, u16)>, site_rva: u64, width: usize) {
    match width {
        2 => base_relocs.push((site_rva, BASED_LOW)),
        4 => base_relocs.push((site_rva, BASED_HIGHLOW)),
        _ => {}
    }
}

/// Apply GNU x86 relocation types 0x0f--0x14. The PE driver has selected GNU.
/// `Ok(false)` leaves the relocation to [`crate::apply`].
pub fn apply(
    file: &mut [u8],
    input: &RelocInput,
    base_relocs: &mut Vec<(u64, u16)>,
    fixed: bool,
) -> Result<bool, Failure> {
    let i386 = input.machine == IMAGE_FILE_MACHINE_I386;
    if !i386 && input.machine != IMAGE_FILE_MACHINE_AMD64 {
        return Ok(false);
    }
    let Some((width, relative)) = form(input.rtype, i386) else { return Ok(false) };
    let addend = read_signed(file, input.field, width)?;
    let value = checked(input, addend, width, relative, fixed)?;
    write_low(file, input.field, width, value)?;
    if !relative && !input.target_absolute {
        move_address(base_relocs, input.site_rva, width);
    }
    Ok(true)
}
