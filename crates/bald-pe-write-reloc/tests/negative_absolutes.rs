//! An absolute symbol's value is a number in two's complement.
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ADDR32, IMAGE_REL_AMD64_REL32,
    IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_REL32,
};
use bald_pe_reloc_field::RelocInput;
use bald_pe_write_reloc::{apply_reloc, gnu_extensions};

const BASE: u64 = 0x10000;
const SITE: u64 = 0x1000;

fn input(machine: u16, rtype: u16, value: i64) -> RelocInput {
    RelocInput {
        target_absolute: true,
        machine,
        field: 0,
        rtype,
        target_rva: value as u64,
        target_section_offset: None,
        target_section_number: None,
        site_rva: SITE,
        image_base: BASE,
    }
}

fn apply(field: u32, input: RelocInput) -> Option<u32> {
    let mut bytes = field.to_le_bytes();
    let result = apply_reloc(&mut bytes, &input, &mut Vec::new());
    assert!(result.is_ok() || bytes == field.to_le_bytes());
    result.ok().map(|()| u32::from_le_bytes(bytes))
}

#[test]
fn relative_fields_reach_below_zero() {
    let distance = -0x2000 - (BASE + SITE + 4) as i64;
    for (machine, rtype) in
        [(IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_REL32), (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_REL32)]
    {
        assert_eq!(apply(0, input(machine, rtype, -0x2000)), Some(distance as u32));
        assert_eq!(apply(0, input(machine, rtype, i64::MIN)), None);
    }
}

#[test]
fn instructions_reach_below_zero() {
    let units = (-0x2000 - (BASE + SITE) as i64) / 4;
    let branch = input(IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_BRANCH26, -0x2000);
    assert_eq!(apply(0x9400_0000, branch), Some(0x9400_0000 | (units as u32 & 0x03ff_ffff)));
    let page = input(IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_PAGEBASE_REL21, -0x2000);
    let pages = -2 - ((BASE + SITE) >> 12) as i64;
    assert_eq!(apply(0x9000_0000, page), Some(bald_aarch64_encoding::patch_adr(0x9000_0000, pages)));
}

#[test]
fn a_word_holds_no_value_below_its_signed_range() {
    for (machine, rtype) in
        [(IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32), (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32)]
    {
        assert_eq!(apply(0, input(machine, rtype, i64::from(i32::MIN))), Some(0x8000_0000));
        assert_eq!(apply(0, input(machine, rtype, i64::from(i32::MIN) - 1)), None);
    }
}

#[test]
fn a_refused_gnu_byte_address_leaves_its_field() {
    let input = RelocInput { target_absolute: false, image_base: 0, ..input(IMAGE_FILE_MACHINE_AMD64, 0x0f, 0x20) };
    let (mut bytes, mut bases) = ([1], Vec::new());
    assert!(gnu_extensions::apply(&mut bytes, &input, &mut bases, false).is_err());
    assert_eq!((bytes, bases.len()), ([1], 0));
    assert!(gnu_extensions::apply(&mut bytes, &input, &mut bases, true).unwrap());
    assert_eq!((bytes, bases.len()), ([0x21], 0));
}
