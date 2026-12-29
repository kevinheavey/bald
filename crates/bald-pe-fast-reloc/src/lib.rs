//! Relocations that touch only their field, and fields of debug sections
//! that wait for the final section count.

pub mod corrections;
pub mod fields;
pub mod thunk;

use bald_binary_read::endian::{ByteOrder, Endian, Le};
use bald_coff_types::{
    IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_AMD64_ADDR64, IMAGE_REL_AMD64_REL32, IMAGE_REL_AMD64_REL32_5,
};
use bald_pe_write_plan::IMAGE_REL_BASED_DIR64;

/// A DWARF field's whole relocation: an addend to add, as the shared writer
/// would (SECREL's section offset; ADDR64's address or, between debug
/// sections, offset). Debug data is not loaded: its base relocations are
/// discarded, so ADDR64 records none.
/// Loaded fields of the ordinary AMD64 forms to a non-absolute target also
/// apply here. A field that does not fit takes the full path for its diagnostic.
#[derive(Clone, Copy)]
pub enum Fast {
    No,
    Add32(u32),
    Add64(u64),
    /// Target RVA minus field width and the REL32_n trailing bytes.
    Rel32(i64),
    /// ADDR64 at this address, with a DIR64 base relocation.
    Address64(u64),
    /// ADDR32NB at this target RVA.
    Rva32(u32),
}

#[inline]
#[must_use]
pub fn loaded_amd64(kind: u16, rva: u64, image_base: u64) -> Fast {
    if kind == IMAGE_REL_AMD64_ADDR64 {
        return Fast::Address64(rva.wrapping_add(image_base));
    }
    let Ok(rva) = u32::try_from(rva) else { return Fast::No };
    if (IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5).contains(&kind) {
        Fast::Rel32(i64::from(rva) - 4 - i64::from(kind - IMAGE_REL_AMD64_REL32))
    } else if kind == IMAGE_REL_AMD64_ADDR32NB {
        Fast::Rva32(rva)
    } else {
        Fast::No
    }
}

/// Apply `fast` to the field at `at`, unless it is `Fast::No` or the field
/// does not fit, which the full path then reports.
#[inline]
pub fn apply_fast(
    fast: Fast,
    file: &mut [u8],
    at: usize,
    site_rva: u64,
    base_relocations: &mut Vec<(u64, u16)>,
) -> bool {
    match fast {
        Fast::Add32(addend) => {
            let Some(field) = Endian::Little.read::<i32>(file, at) else { return false };
            let Some(value) = addend.checked_add_signed(field) else { return false };
            Le::put_at::<u32>(file, at, value);
        }
        Fast::Add64(addend) => {
            let Some(field) = Endian::Little.read::<u64>(file, at) else { return false };
            Le::put_at::<u64>(file, at, field.wrapping_add(addend));
        }
        Fast::Rel32(adjusted) => {
            let Ok(site) = u32::try_from(site_rva) else { return false };
            let Some(field) = Endian::Little.read::<i32>(file, at) else { return false };
            let Ok(value) = i32::try_from(adjusted - i64::from(site) + i64::from(field)) else { return false };
            Le::put_at::<i32>(file, at, value);
        }
        Fast::Address64(address) => {
            let Some(field) = Endian::Little.read::<u64>(file, at) else { return false };
            Le::put_at::<u64>(file, at, field.wrapping_add(address));
            base_relocations.push((site_rva, IMAGE_REL_BASED_DIR64));
        }
        Fast::Rva32(target) => {
            let Some(field) = Endian::Little.read::<i32>(file, at) else { return false };
            let Some(value) = target.checked_add_signed(field) else { return false };
            Le::put_at::<u32>(file, at, value);
        }
        Fast::No => return false,
    }
    true
}

/// The RVA field of an ordinary section, whose sum with its addend may also
/// be below zero. Leaves a field that does not fit to the full path.
pub fn write_local_rva(file: &mut [u8], field: usize, target: u64) -> bool {
    let Ok(target) = u32::try_from(target) else { return false };
    let Some(addend) = Endian::Little.read::<i32>(file, field) else { return false };
    let value = i64::from(target) + i64::from(addend);
    if value > i64::from(u32::MAX) {
        return false;
    }
    Le::put_at::<u32>(file, field, value as u32);
    true
}

/// Add to a 32-bit field modulo 4 GiB, if the image has it.
#[must_use]
pub fn add_wrapping(file: &mut [u8], field: usize, value: u32) -> bool {
    let Some(addend) = Endian::Little.read::<u32>(file, field) else { return false };
    Le::put_at::<u32>(file, field, addend.wrapping_add(value));
    true
}

/// Store the address `value`, of four bytes in a PE32 image, if the image has
/// the field.
#[must_use]
pub fn write_address(file: &mut [u8], field: usize, value: u64, pe32: bool) -> bool {
    if pe32 {
        let Ok(value) = u32::try_from(value) else { return false };
        if Endian::Little.read::<u32>(file, field).is_none() {
            return false;
        }
        Le::put_at::<u32>(file, field, value);
    } else {
        if Endian::Little.read::<u64>(file, field).is_none() {
            return false;
        }
        Le::put_at::<u64>(file, field, value);
    }
    true
}

/// Drop the SECTION sites inside file ranges written again after the section
/// count was final. The ranges must be disjoint.
#[inline(always)]
pub fn discard_rewritten(sites: &mut Vec<usize>, rewritten: &mut [std::ops::Range<usize>]) {
    if !sites.is_empty() {
        // Disjoint file ranges: a sorted search keeps a DWARF link with many
        // deferred sections linear in its sites.
        rewritten.sort_unstable_by_key(|range| (range.start, range.end));
        sites.retain(|&at| {
            let next = rewritten.partition_point(|range| range.start <= at);
            next == 0 || rewritten[next - 1].end <= at
        });
    }
}

/// Include the generated .reloc header in SECTION's absolute-symbol sentinel.
pub fn finish_absolute_sections(file: &mut [u8], sites: &[usize], has_reloc: bool) {
    if has_reloc {
        for &at in sites {
            let value = Le::get_at::<u16>(file, at);
            Le::put_at::<u16>(file, at, value.wrapping_add(1));
        }
    }
}

#[test]
fn fast_relative_fields_include_the_trailing_byte_count() {
    use bald_coff_types::IMAGE_REL_AMD64_REL32 as REL32;
    let mut base = Vec::new();
    for extra in 0..=5 {
        let mut field = (-2i32).to_le_bytes();
        let fast = loaded_amd64(REL32 + extra, 0x1020, 0);
        assert!(apply_fast(fast, &mut field, 0, 0x1000, &mut base));
        assert_eq!(i32::from_le_bytes(field), 0x20 - 4 - 2 - i32::from(extra));
    }
    let mut field = [0; 4];
    for target in [u64::from(u32::MAX), u64::from(u32::MAX) + 1] {
        assert!(!apply_fast(loaded_amd64(REL32, target, 0), &mut field, 0, 0, &mut base));
    }
    assert_eq!(field, [0; 4]);
    assert!(base.is_empty());
}
