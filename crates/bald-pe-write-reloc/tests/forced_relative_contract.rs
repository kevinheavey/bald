use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR64,
    IMAGE_REL_AMD64_REL32, IMAGE_REL_AMD64_REL32_5, IMAGE_REL_ARM64_REL32,
};
use bald_pe_reloc_field::RelocInput;
use bald_pe_write_plan::RelocTarget;
use bald_pe_write_reloc::{apply_reloc, apply_unresolved};

fn input(kind: u16, base: u64, site: u64) -> RelocInput {
    RelocInput {
        target_absolute: true,
        machine: IMAGE_FILE_MACHINE_AMD64,
        field: 0,
        rtype: kind,
        target_rva: 0,
        target_section_offset: None,
        target_section_number: None,
        site_rva: site,
        image_base: base,
    }
}

#[test]
fn forced_missing_relative_fields_match_each_lld_rel32_bias_and_addend() {
    for kind in IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5 {
        for (base, site) in [(0x140000000u64, 0x1000u64), (u64::MAX - 3, 0x20)] {
            for addend in [i32::MIN, -7, 0, 9, i32::MAX] {
                let input = input(kind, base, site);
                let mut bytes = addend.to_le_bytes();
                assert!(apply_unresolved(&mut bytes, input, RelocTarget::placeholder(0)).unwrap());
                let bias = u32::from(kind - IMAGE_REL_AMD64_REL32) + 4;
                let expected = (addend as u32).wrapping_sub(base as u32).wrapping_sub(site as u32).wrapping_sub(bias);
                assert_eq!(u32::from_le_bytes(bytes), expected);
            }
        }
    }
}

#[test]
fn a_forced_missing_arm64_relative_field_is_truncated_like_lld() {
    let mut relocation = input(IMAGE_REL_ARM64_REL32, 0x140000000, 0x1000);
    relocation.machine = IMAGE_FILE_MACHINE_ARM64;
    let mut bytes = [9, 0, 0, 0];
    assert!(apply_unresolved(&mut bytes, relocation, RelocTarget::placeholder(0)).unwrap());
    assert_eq!(u32::from_le_bytes(bytes), 9u32.wrapping_sub(0x40001004));
}

#[test]
fn inspection_helper_does_not_apply_to_other_targets_or_relocations() {
    let original = input(IMAGE_REL_AMD64_REL32, 0x140000000, 0x1000);
    for rejected in [
        RelocInput { target_absolute: false, ..original },
        RelocInput { target_rva: 1, ..original },
        RelocInput { machine: IMAGE_FILE_MACHINE_I386, ..original },
        RelocInput { machine: IMAGE_FILE_MACHINE_ARM64, ..original },
        RelocInput { rtype: IMAGE_REL_AMD64_ADDR64, ..original },
    ] {
        let mut bytes = [0xa5; 4];
        assert!(!apply_unresolved(&mut bytes, rejected, RelocTarget::placeholder(0)).unwrap());
        assert_eq!(bytes, [0xa5; 4]);
    }
}

#[test]
fn ordinary_defined_absolute_zero_still_cannot_wrap_to_another_address() {
    for kind in IMAGE_REL_AMD64_REL32..=IMAGE_REL_AMD64_REL32_5 {
        let mut bytes = [0; 4];
        let error = apply_reloc(&mut bytes, &input(kind, 0x140000000, 0x1000), &mut Vec::new()).unwrap_err();
        let original = input(kind, 0x140000000, 0x1000);
        assert!(!apply_unresolved(&mut bytes, original, RelocTarget::absolute_value(0)).unwrap());
        assert!(error.to_string().contains("exceeds signed 32 bits"));
        assert_eq!(bytes, [0; 4]);
    }
}
