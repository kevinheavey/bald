//! ARM64 instruction fields.
use crate::RelocInput;
use bald_aarch64_encoding::{adr_immediate, patch_adr, patch_field};
use bald_coff_types::{
    IMAGE_REL_ARM64_ABSOLUTE, IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR32NB, IMAGE_REL_ARM64_ADDR64,
    IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_ARM64_PAGEBASE_REL21,
    IMAGE_REL_ARM64_PAGEOFFSET_12A, IMAGE_REL_ARM64_PAGEOFFSET_12L, IMAGE_REL_ARM64_REL21, IMAGE_REL_ARM64_REL32,
    IMAGE_REL_ARM64_SECREL, IMAGE_REL_ARM64_SECREL_HIGH12A, IMAGE_REL_ARM64_SECREL_LOW12A,
    IMAGE_REL_ARM64_SECREL_LOW12L, IMAGE_REL_ARM64_SECTION,
};
use bald_pe_output_field::{Failure, fits_signed, output_field, write_checked_i32};

/// Apply a relocation to a target in the image. Page-relative forms
/// (ADRP/ADD/LDR, branches) are position-independent within the image and
/// need no base relocation; only the ADDR32/ADDR64 forms do. Instruction
/// immediates are inserted by read-modify-write so register/opcode bits
/// survive.
pub(crate) fn apply(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<(), Failure> {
    let (field, target, site) = (input.field, input.target_rva, input.site_rva);
    match input.rtype {
        IMAGE_REL_ARM64_ABSOLUTE => Ok(()),
        IMAGE_REL_ARM64_ADDR32 => crate::address32(file, input, base_relocs),
        IMAGE_REL_ARM64_ADDR32NB => crate::rva32(file, input),
        IMAGE_REL_ARM64_ADDR64 => crate::address64(file, input, base_relocs),
        IMAGE_REL_ARM64_SECREL => crate::section_offset(file, input),
        IMAGE_REL_ARM64_SECTION => crate::section_number(file, input),
        IMAGE_REL_ARM64_PAGEBASE_REL21 => patch_address(file, field, target, site, 12),
        IMAGE_REL_ARM64_REL21 => patch_address(file, field, target, site, 0),
        IMAGE_REL_ARM64_PAGEOFFSET_12A => patch_add(file, field, target),
        IMAGE_REL_ARM64_PAGEOFFSET_12L => patch_access(file, field, target),
        IMAGE_REL_ARM64_BRANCH26 => patch_branch(file, field, target, site, 28),
        IMAGE_REL_ARM64_BRANCH19 => patch_branch(file, field, target, site, 21),
        IMAGE_REL_ARM64_BRANCH14 => patch_branch(file, field, target, site, 16),
        IMAGE_REL_ARM64_REL32 => {
            let output = output_field::<4>(file, field)?;
            let value = i128::from(i32::from_le_bytes(*output)) + i128::from(target) - i128::from(site) - 4;
            write_checked_i32(output, value)
        }
        IMAGE_REL_ARM64_SECREL_LOW12A => match input.target_section_offset {
            Some(offset) => patch_add(file, field, offset),
            None => Err(Failure::NoSection),
        },
        IMAGE_REL_ARM64_SECREL_HIGH12A => match input.target_section_offset {
            Some(offset) => patch_high(file, field, offset),
            None => Err(Failure::NoSection),
        },
        IMAGE_REL_ARM64_SECREL_LOW12L => match input.target_section_offset {
            Some(offset) => patch_access(file, field, offset),
            None => Err(Failure::NoSection),
        },
        _ => Err(Failure::Unsupported),
    }
}

/// ARM64 fields against an absolute symbol, such as one /FORCE:UNRESOLVED
/// leaves at zero. ADRP and ADR take its address when in reach and otherwise
/// become a MOVZ of it into the same register, so a reference to a missing
/// symbol reads null where lld-link truncates the page delta and reads
/// elsewhere. A branch goes there directly only when in reach; others were
/// routed to a thunk before this.
pub(crate) fn apply_absolute(file: &mut [u8], input: &RelocInput) -> Result<(), Failure> {
    let (field, target) = (input.field, input.target_rva);
    let site = input.image_base.wrapping_add(input.site_rva);
    match input.rtype {
        IMAGE_REL_ARM64_ABSOLUTE => Ok(()),
        IMAGE_REL_ARM64_ADDR32 => crate::absolute32(file, input),
        IMAGE_REL_ARM64_ADDR32NB => crate::absolute_rva32(file, input),
        IMAGE_REL_ARM64_ADDR64 => crate::add64(file, field, target),
        IMAGE_REL_ARM64_SECTION => crate::section_number(file, input),
        IMAGE_REL_ARM64_PAGEBASE_REL21 => patch_constant(file, field, target, site, 12),
        IMAGE_REL_ARM64_REL21 => patch_constant(file, field, target, site, 0),
        IMAGE_REL_ARM64_PAGEOFFSET_12A => patch_add(file, field, target),
        IMAGE_REL_ARM64_PAGEOFFSET_12L => patch_access(file, field, target),
        IMAGE_REL_ARM64_BRANCH26 => patch_branch(file, field, target, site, 28),
        IMAGE_REL_ARM64_BRANCH19 => patch_branch(file, field, target, site, 21),
        IMAGE_REL_ARM64_BRANCH14 => patch_branch(file, field, target, site, 16),
        IMAGE_REL_ARM64_REL32 => crate::absolute_relative32(file, input, 0),
        _ => Err(Failure::Unsupported),
    }
}

/// Add an instruction's immediate, which counts units of `1 << scale` bytes,
/// to `offset` and keep what lies within a page.
#[inline(always)]
fn imm12_word(orig: u32, offset: u64, scale: u32) -> u32 {
    let encoded = ((offset & 0xfff) >> scale) as u32 + ((orig >> 10) & 0xfff);
    patch_field(orig, 10, 12, encoded & (0xfff >> scale))
}

/// ADD/ADDS immediate: the low 12 bits of the target, into bits 21:10.
#[inline]
fn patch_add(file: &mut [u8], field: usize, offset: u64) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    *output = imm12_word(orig, offset, 0).to_le_bytes();
    Ok(())
}

/// ADD/ADDS immediate: bits 12 to 23 of a section offset. The immediate is a
/// byte addend, as LLVM's assembler writes it and lld-link reads it: add it
/// before taking the high half.
fn patch_high(file: &mut [u8], field: usize, offset: u64) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    let value = offset.saturating_add(u64::from((orig >> 10) & 0xfff)) >> 12;
    if value > 0xfff {
        return Err(Failure::Overflow(i128::from(value)));
    }
    *output = patch_field(orig, 10, 12, value as u32).to_le_bytes();
    Ok(())
}

/// The unsigned immediate of a load or store, in units of its access size.
/// Scalar accesses encode log2(size) in bits 31:30; a 128-bit SIMD/FP access
/// uses an additional pair of opcode bits and so has scale 4 despite size
/// bits 00.
#[inline]
fn patch_access(file: &mut [u8], field: usize, offset: u64) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    let wide = orig & 0x0480_0000 == 0x0480_0000;
    let scale = (orig >> 30) + if wide { 4 } else { 0 };
    if offset & ((1u64 << scale) - 1) != 0 {
        return Err(Failure::Misaligned((offset & 0xfff) as i64));
    }
    *output = imm12_word(orig, offset, scale).to_le_bytes();
    Ok(())
}

/// Units of `1 << shift` bytes from `site` to the target that the ADR or ADRP
/// `orig` names, and that target.
#[inline(always)]
fn address(orig: u32, target: i128, site: i128, shift: u32) -> (i128, i128) {
    let target = target + i128::from(adr_immediate(orig));
    ((target >> shift) - (site >> shift), target)
}

#[inline(always)]
fn fits_adr(units: i128) -> bool {
    (-(1i128 << 20)..1i128 << 20).contains(&units)
}

/// Patch ADR (`shift` 0) or ADRP (`shift` 12) while preserving the signed
/// implicit addend already encoded in the split 21-bit immediate.
#[inline]
fn patch_address(file: &mut [u8], field: usize, target: u64, site: u64, shift: u32) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    let (units, _) = address(orig, i128::from(target), i128::from(site), shift);
    if !fits_adr(units) {
        return Err(Failure::Overflow(units));
    }
    *output = patch_adr(orig, units as i64).to_le_bytes();
    Ok(())
}

/// ADR or ADRP to an absolute value, or a MOVZ of it if out of reach.
fn patch_constant(file: &mut [u8], field: usize, target: u64, site: u64, shift: u32) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    let (units, target) = address(orig, i128::from(target as i64), i128::from(site), shift);
    if fits_adr(units) {
        *output = patch_adr(orig, units as i64).to_le_bytes();
        return Ok(());
    }
    let value = target >> shift << shift;
    if !(0..=0xffff).contains(&value) {
        return Err(Failure::Overflow(value));
    }
    // movz xd, #value
    *output = (0xd280_0000 | ((value as u32) << 5) | (orig & 0x1f)).to_le_bytes();
    Ok(())
}

/// The reach of a branch relocation, in bits of byte distance.
#[inline]
pub fn branch_bits(rtype: u16) -> Option<u32> {
    match rtype {
        IMAGE_REL_ARM64_BRANCH26 => Some(28),
        IMAGE_REL_ARM64_BRANCH19 => Some(21),
        IMAGE_REL_ARM64_BRANCH14 => Some(16),
        _ => None,
    }
}

/// Decode a COFF branch's signed byte addend, excluding opcode/register bits.
#[inline]
pub fn branch_addend(instruction: u32, bits: u32) -> i64 {
    let lsb = if bits == 28 { 0 } else { 5 };
    let width = bits - 2;
    let encoded = (instruction >> lsb) & ((1 << width) - 1);
    if encoded == 0 {
        return 0;
    }
    let shift = 32 - width;
    i64::from((encoded << shift) as i32 >> shift) << 2
}

pub fn branch_offset_fits(delta: i64, bits: u32) -> bool {
    delta & 3 == 0 && fits_signed(delta, bits)
}

/// Patch a B/BL (28 bits of byte distance), B.cond/CBZ (21) or TBZ/TBNZ (16).
#[inline(always)]
fn patch_branch(file: &mut [u8], field: usize, target: u64, site: u64, bits: u32) -> Result<(), Failure> {
    let output = output_field::<4>(file, field)?;
    let orig = u32::from_le_bytes(*output);
    let delta = target.wrapping_add_signed(branch_addend(orig, bits)).wrapping_sub(site) as i64;
    if delta & 3 != 0 {
        return Err(Failure::Misaligned(delta));
    }
    if !fits_signed(delta, bits) {
        return Err(Failure::Overflow(i128::from(delta)));
    }
    let lsb = if bits == 28 { 0 } else { 5 };
    *output = patch_field(orig, lsb, bits - 2, (delta >> 2) as u32).to_le_bytes();
    Ok(())
}
