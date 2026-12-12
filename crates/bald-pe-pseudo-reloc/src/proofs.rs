// The roster is in input order, while the RVA order is 1, 2, 0.
// A missing ordinal may point into an otherwise authorized address.
#[allow(dead_code, reason = "used by kani::stub")]
fn skip_diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[allow(dead_code, reason = "used by kani::stub")]
fn skip_error_drop(_: &mut anyhow::Error) {}

#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, skip_error_drop)]
#[kani::stub(std::fmt::format, skip_diagnostic)]
#[kani::proof]
#[kani::unwind(8)]
fn only_reserved_ordinals_authorize_wrapping_fields() {
    use bald_coff_types::{
        IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ADDR32, IMAGE_REL_ARM64_ADDR32,
    };
    let roster = [(0usize, 0usize, 2usize), (0, 2, 0), (1, 0, 1)];
    let offsets = [8u64, 0, 4];
    let table = super::Table {
        entries: (0..3)
            .map(|i| super::Entry { input: roster[i], import: b"x", offset: offsets[i], bits: 32 })
            .collect(),
        runtime_relocator_known: true,
        relocator_reference: None,
        loader: None,
        record: None,
    };
    let site: (usize, usize, usize) = kani::any();
    let mut matched = None;
    for i in 0..3 {
        if site == roster[i] {
            matched = Some(i);
        }
    }
    let rva = 0x2000 + offsets[matched.unwrap_or(0)];
    let (target, base, absolute): (u64, u64, bool) = kani::any();
    let (machine, rtype): (u16, u16) = kani::any();
    let supported = (machine == IMAGE_FILE_MACHINE_AMD64 && rtype == IMAGE_REL_AMD64_ADDR32)
        || (machine == IMAGE_FILE_MACHINE_ARM64 && rtype == IMAGE_REL_ARM64_ADDR32);
    let accepted = matched.is_some() && !absolute && supported;
    let input = bald_pe_write_reloc::RelocInput {
        target_absolute: absolute,
        machine,
        field: 1,
        rtype,
        target_rva: target,
        target_section_offset: None,
        target_section_number: None,
        site_rva: rva,
        image_base: base,
    };
    let original: [u8; 6] = kani::any();
    let mut file = original;
    let mut relocations = Vec::with_capacity(2);
    relocations.push((12, 7));
    let Ok(result) = table.apply_narrow_address(&mut file, input, site, &mut relocations) else { panic!() };
    assert!(result == accepted);
    let addend = u32::from_le_bytes([original[1], original[2], original[3], original[4]]);
    let sum = u128::from(addend) + u128::from(target) + u128::from(base);
    let mut expected = original;
    if accepted {
        expected[1..5].copy_from_slice(&(sum as u32).to_le_bytes());
    }
    assert!(file == expected);
    assert!(relocations[0] == (12, 7) && relocations.len() == 1 + usize::from(accepted));
    if accepted {
        assert!(relocations[1] == (rva, 3));
    }
    kani::cover!(accepted && matched == Some(0) && sum > u128::from(u64::MAX), "wrap at the highest RVA");
    kani::cover!(accepted && matched == Some(1) && machine == IMAGE_FILE_MACHINE_ARM64, "ARM64 first RVA");
    kani::cover!(accepted && matched == Some(2), "last input");
    kani::cover!(matched.is_none() && supported && !absolute && site == (0, 0, 1), "neighboring miss");
    kani::cover!(matched.is_some() && supported && absolute, "absolute target excluded");
    std::mem::forget(table);
}
