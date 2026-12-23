//! What a PE relocation writes, without diagnostics or allocation, so that
//! Lean can prove it (`verification/aeneas/PeReloc*.lean`).
//! `bald-pe-write-reloc` turns a [`Failure`] into its message.
#![forbid(unsafe_code)]

pub mod arm64;
pub mod debug;
pub mod forced;
pub mod gnu;

use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ABSOLUTE, IMAGE_REL_AMD64_ADDR32,
    IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_REL32, IMAGE_REL_AMD64_REL32_5,
    IMAGE_REL_AMD64_SECREL, IMAGE_REL_AMD64_SECTION, IMAGE_REL_I386_ABSOLUTE, IMAGE_REL_I386_DIR32,
    IMAGE_REL_I386_DIR32NB, IMAGE_REL_I386_REL32, IMAGE_REL_I386_SECREL, IMAGE_REL_I386_SECTION,
};
use bald_pe_output_field::{BASED_DIR64, BASED_HIGHLOW, Failure, output_field, write_checked_i32, write_checked_u32};

/// GNU's 64-bit PC-relative AMD64 relocation type.
pub const GNU_AMD64_PC64: u16 = 0x000e;

#[derive(Clone, Copy)]
pub struct RelocInput {
    pub target_absolute: bool,
    pub machine: u16,
    pub field: usize,
    pub rtype: u16,
    /// An RVA, or an absolute symbol's value in two's complement.
    pub target_rva: u64,
    pub target_section_offset: Option<u64>,
    pub target_section_number: Option<u16>,
    pub site_rva: u64,
    pub image_base: u64,
}

/// ADDR32's signed addend can cancel at most 2 GiB. Bound the unsigned
/// address first so ordinary PE addresses need only word-sized arithmetic.
#[inline]
fn write_address32(field: &mut [u8; 4], target: u64, base: u64) -> Result<(), Failure> {
    let addend = i32::from_le_bytes(*field);
    if let Some(address) = target.checked_add(base)
        && address <= 0x1_7fff_ffff
    {
        let value = address as i64 + i64::from(addend);
        if value < (1i64 << 32) {
            *field = (value as u32).to_le_bytes();
            return Ok(());
        }
    }
    write_checked_u32(field, i128::from(target) + i128::from(base) + i128::from(addend))
}

#[inline]
fn write_relative32(field: &mut [u8; 4], target: u64, site: u64, extra: u16) -> Result<(), Failure> {
    let addend = i32::from_le_bytes(*field);
    if target <= 0xffff_ffff && site <= 0xffff_ffff {
        let value = target as i64 - site as i64 - 4 - i64::from(extra) + i64::from(addend);
        if (-(1i64 << 31)..1i64 << 31).contains(&value) {
            *field = (value as i32).to_le_bytes();
            return Ok(());
        }
    }
    let value = i128::from(target) - i128::from(site) - 4 - i128::from(extra) + i128::from(addend);
    write_checked_i32(field, value)
}

/// ADDR32NB: an unsigned RVA with a signed addend.
#[inline]
pub(crate) fn rva32(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let output = output_field::<4>(file, input.field)?;
    let value = i128::from(i32::from_le_bytes(*output)) + i128::from(input.target_rva);
    write_checked_u32(output, value)
}

/// ADDR32: the target's address, which the loader moves with the image.
#[inline]
pub(crate) fn address32(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<(), Failure> {
    let output = output_field::<4>(file, input.field)?;
    write_address32(output, input.target_rva, input.image_base)?;
    base_relocs.push((input.site_rva, BASED_HIGHLOW));
    Ok(())
}

/// ADDR64, modulo 2^64.
#[inline]
pub(crate) fn address64(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<(), Failure> {
    let output = output_field::<8>(file, input.field)?;
    let value = u64::from_le_bytes(*output).wrapping_add(input.target_rva).wrapping_add(input.image_base);
    *output = value.to_le_bytes();
    base_relocs.push((input.site_rva, BASED_DIR64));
    Ok(())
}

/// SECREL: the target's offset in its output section.
#[inline]
pub(crate) fn section_offset(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let Some(offset) = input.target_section_offset else { return Err(Failure::NoSection) };
    let output = output_field::<4>(file, input.field)?;
    if offset > 0xffff_ffff {
        return Err(Failure::SectionOffset(offset));
    }
    if input.machine == IMAGE_FILE_MACHINE_I386 {
        let value = u32::from_le_bytes(*output).wrapping_add(offset as u32);
        *output = value.to_le_bytes();
        return Ok(());
    }
    let value = i128::from(i32::from_le_bytes(*output)) + i128::from(offset);
    write_checked_u32(output, value)
}

/// SECTION: the number of the target's output section, modulo 2^16.
#[inline]
pub(crate) fn section_number(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let Some(section) = input.target_section_number else { return Err(Failure::NoSection) };
    let output = output_field::<2>(file, input.field)?;
    let value = u16::from_le_bytes(*output).wrapping_add(section);
    *output = value.to_le_bytes();
    Ok(())
}

/// Add `value` to a 32-bit field, in an address space of that size.
#[inline]
pub(crate) fn add32(file: &mut [u8], at: usize, value: u64) -> Result<(), Failure> {
    let output = output_field::<4>(file, at)?;
    let value = u32::from_le_bytes(*output).wrapping_add(value as u32);
    *output = value.to_le_bytes();
    Ok(())
}

#[inline]
fn add64(file: &mut [u8], at: usize, value: u64) -> Result<(), Failure> {
    let output = output_field::<8>(file, at)?;
    let value = u64::from_le_bytes(*output).wrapping_add(value);
    *output = value.to_le_bytes();
    Ok(())
}

/// Apply one relocation of an x64, ARM64 or i386 object, as Microsoft
/// numbers them, and record the base relocation that it needs.
#[inline]
pub fn apply(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<(), Failure> {
    if input.target_absolute {
        return apply_absolute(file, input);
    }
    if input.machine == IMAGE_FILE_MACHINE_ARM64 {
        return arm64::apply(file, input, base_relocs);
    }
    if input.machine == IMAGE_FILE_MACHINE_I386 {
        return apply_i386(file, input, base_relocs);
    }
    match input.rtype {
        IMAGE_REL_AMD64_ABSOLUTE => Ok(()),
        IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5 => {
            let output = output_field::<4>(file, input.field)?;
            write_relative32(output, input.target_rva, input.site_rva, input.rtype - IMAGE_REL_AMD64_REL32)
        }
        // GNU as's R_X86_64_PC64 (BFD's R_AMD64_PCRQUAD), for a 64-bit
        // difference across sections (`.quad a - b`): REL32's form on a
        // 64-bit field, relative to the end of the field (GNU ld PR 17955).
        // Microsoft gives the number to SREL32, which no compiler emits.
        GNU_AMD64_PC64 => add64(file, input.field, input.target_rva.wrapping_sub(input.site_rva).wrapping_sub(8)),
        IMAGE_REL_AMD64_ADDR64 => address64(file, input, base_relocs),
        IMAGE_REL_AMD64_ADDR32 => address32(file, input, base_relocs),
        IMAGE_REL_AMD64_ADDR32NB => rva32(file, input),
        IMAGE_REL_AMD64_SECREL => section_offset(file, input),
        IMAGE_REL_AMD64_SECTION => section_number(file, input),
        _ => Err(Failure::Unsupported),
    }
}

/// The i386 relocations: DIR32 (a virtual address, which the loader moves
/// with a HIGHLOW base relocation), DIR32NB (an RVA), REL32 (from the end of
/// the field), and the debug forms SECTION and SECREL. Address arithmetic
/// wraps in the 32-bit address space, so `table - 0x80000001` in a DLL above
/// 2 GiB may pass 4 GiB with its addend read as unsigned.
fn apply_i386(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<(), Failure> {
    match input.rtype {
        IMAGE_REL_I386_ABSOLUTE => Ok(()),
        IMAGE_REL_I386_DIR32 => {
            add32(file, input.field, input.target_rva.wrapping_add(input.image_base))?;
            base_relocs.push((input.site_rva, BASED_HIGHLOW));
            Ok(())
        }
        IMAGE_REL_I386_DIR32NB => add32(file, input.field, input.target_rva),
        IMAGE_REL_I386_REL32 => add32(file, input.field, input.target_rva.wrapping_sub(input.site_rva).wrapping_sub(4)),
        IMAGE_REL_I386_SECTION => section_number(file, input),
        IMAGE_REL_I386_SECREL => section_offset(file, input),
        _ => Err(Failure::Unsupported),
    }
}

/// A relocation against a value that does not move with the image.
fn apply_absolute(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    if input.machine == IMAGE_FILE_MACHINE_ARM64 {
        return arm64::apply_absolute(file, input);
    }
    if input.machine == IMAGE_FILE_MACHINE_I386 {
        return match input.rtype {
            IMAGE_REL_I386_ABSOLUTE => Ok(()),
            IMAGE_REL_I386_DIR32 => add32(file, input.field, input.target_rva),
            IMAGE_REL_I386_DIR32NB => add32(file, input.field, input.target_rva.wrapping_sub(input.image_base)),
            IMAGE_REL_I386_REL32 => add32(file, input.field, absolute_distance(input).wrapping_sub(4)),
            IMAGE_REL_I386_SECTION => section_number(file, input),
            _ => Err(Failure::Unsupported),
        };
    }
    match input.rtype {
        IMAGE_REL_AMD64_ABSOLUTE => Ok(()),
        IMAGE_REL_AMD64_ADDR64 => add64(file, input.field, input.target_rva),
        IMAGE_REL_AMD64_ADDR32 => absolute32(file, input),
        IMAGE_REL_AMD64_ADDR32NB => absolute_rva32(file, input),
        IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5 => {
            absolute_relative32(file, input, input.rtype - IMAGE_REL_AMD64_REL32)
        }
        IMAGE_REL_AMD64_SECTION => section_number(file, input),
        GNU_AMD64_PC64 => add64(file, input.field, absolute_distance(input).wrapping_sub(8)),
        _ => Err(Failure::Unsupported),
    }
}

/// The distance from the field to an absolute value, modulo 2^64.
#[inline]
fn absolute_distance(input: &RelocInput) -> u64 {
    input.target_rva.wrapping_sub(input.image_base).wrapping_sub(input.site_rva)
}

pub(crate) fn absolute32(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let field = output_field::<4>(file, input.field)?;
    let value = i128::from(i32::from_le_bytes(*field)) + i128::from(input.target_rva as i64);
    write_checked_u32(field, value)
}

/// PE32+ loader addresses add an unsigned RVA to the full image base. A
/// wrapped difference would name a different address.
pub(crate) fn absolute_rva32(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let field = output_field::<4>(file, input.field)?;
    let value =
        i128::from(input.target_rva as i64) - i128::from(input.image_base) + i128::from(i32::from_le_bytes(*field));
    if value < 0 {
        return Err(Failure::Overflow(value));
    }
    write_checked_u32(field, value)
}

pub(crate) fn absolute_relative32(file: &mut [u8], input: &RelocInput, extra: u16) -> Result<(), Failure> {
    let field = output_field::<4>(file, input.field)?;
    let value = i128::from(i32::from_le_bytes(*field)) + i128::from(input.target_rva as i64)
        - i128::from(input.image_base)
        - i128::from(input.site_rva)
        - 4
        - i128::from(extra);
    write_checked_i32(field, value)
}
