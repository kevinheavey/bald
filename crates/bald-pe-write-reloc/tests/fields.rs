use bald_pe_fast_reloc::write_local_rva;
use bald_pe_reloc_field::RelocInput;
use bald_pe_write_reloc::apply_reloc;

#[test]
fn checked_rva_fields_match_general_relocations_at_boundaries() {
    for (machine, rtype) in [(0x8664, 3), (0x14c, 7)] {
        for target in [0, 1, 0x1000, u64::from(u32::MAX), u64::MAX] {
            for addend in [i32::MIN, -1, 0, 1, i32::MAX] {
                for field in [0usize, 3, 9, usize::MAX] {
                    let mut input = [0x55; 12];
                    if let Some(bytes) = field.checked_add(4).and_then(|end| input.get_mut(field..end)) {
                        bytes.copy_from_slice(&addend.to_le_bytes());
                    }
                    let mut fast = input;
                    let mut general = input;
                    let used = write_local_rva(&mut fast, field, target);
                    let result = apply_reloc(
                        &mut general,
                        &RelocInput {
                            target_absolute: false,
                            machine,
                            field,
                            rtype,
                            target_rva: target,
                            target_section_offset: None,
                            target_section_number: None,
                            site_rva: 0,
                            image_base: 0x140000000,
                        },
                        &mut Vec::new(),
                    );
                    // i386 arithmetic wraps where the fast path leaves a field to the general one.
                    let fits =
                        result.is_ok() && (machine != 0x14c || i128::from(target) + i128::from(addend) < 1 << 32);
                    assert_eq!(used, fits, "{machine:x} {target:x} {addend} {field}");
                    assert_eq!(fast, if used { general } else { input });
                }
            }
        }
    }
}
