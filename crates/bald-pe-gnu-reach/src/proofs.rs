#[kani::proof]
#[kani::unwind(9)]
fn relative_write_is_exact_or_unchanged() {
    let before: [u8; 8] = kani::any();
    let mut out = before;
    let (target, site, virtual_address, rtype): (u64, u64, u32, u16) = kani::any();
    let r = bald_coff_types::Reloc { virtual_address, rtype, symbol: bald_coff_types::SymbolId::from_u32(0) };
    let success = super::apply_relative(&mut out, r, (target, site));
    let i = virtual_address as usize;
    let mut expected = before;
    let mut fits = false;
    if (4..=9).contains(&rtype) && i <= 4 && target <= 0xffff_ffff && site <= 0xffff_ffff {
        let old = i32::from_le_bytes(before[i..i + 4].try_into().unwrap());
        let delta = i128::from(target) + i128::from(old) - i128::from(site) - i128::from(rtype);
        if let Ok(value) = i32::try_from(delta) {
            expected[i..i + 4].copy_from_slice(&value.to_le_bytes());
            fits = true;
        }
    }
    assert_eq!(success, fits);
    assert_eq!(out, expected);
    kani::cover!(success && rtype == 9 && i == 4, "REL32_5 at exact end");
}

// The contract is whether a truncation is diagnosed. The spelling and
// allocation of the diagnostic do not participate in the arithmetic.
#[allow(dead_code, reason = "used by kani::stub")]
fn diagnostic(_: &str) -> String {
    String::new()
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::stub(<str as std::borrow::ToOwned>::to_owned, diagnostic)]
fn disp32_wraps_before_addend_but_addr32nb_checks_both() {
    use super::{
        Field, IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32NB, IMAGE_REL_I386_REL32,
        truncated,
    };
    let target: u64 = kani::any();
    let image_base: u64 = kani::any();
    let site_rva: u64 = kani::any();
    let addend: i32 = kani::any();
    let absolute = kani::any::<bool>();
    let undefined_weak = absolute && kani::any::<bool>();
    let i386 = Field {
        machine: IMAGE_FILE_MACHINE_I386,
        rtype: IMAGE_REL_I386_REL32,
        target,
        image_base,
        site_rva,
        addend,
        absolute,
        undefined_weak,
    };
    let amd64 = Field { machine: IMAGE_FILE_MACHINE_AMD64, rtype: IMAGE_REL_AMD64_ADDR32NB, ..i386 };
    let span = 1i128 << 32;
    let half = span / 2;
    let rva = i128::from(target) - i128::from(image_base);
    let raw = if absolute { rva } else { i128::from(target) } - i128::from(site_rva) - 4;
    // Center the displacement modulo 2^32 before adding the signed addend.
    let centered = ((raw + half) & (span - 1)) - half;
    let sum = centered + i128::from(addend);
    let overflows = sum < -half || sum >= half;
    let disp32 = truncated(i386);
    assert!(disp32.is_some() == (overflows && !undefined_weak));

    // Both the absolute-to-RVA conversion and the final sum must fit,
    // even if the addend would cancel a failed conversion.
    let final_rva = rva + i128::from(addend);
    let fits = |address: i128| address >= -span && address < span;
    let nb = truncated(amd64);
    assert!(nb.is_some() == (absolute && !(fits(rva) && fits(final_rva))));
    kani::cover!(undefined_weak && overflows && disp32.is_none(), "undefined weak DISP32");
    kani::cover!(raw != centered && !overflows && !absolute, "valid wrapped displacement");
    kani::cover!(!undefined_weak && sum == half, "DISP32 one above");
    kani::cover!(!undefined_weak && sum == -half - 1, "DISP32 one below");
    kani::cover!(absolute && rva == span && addend == -1, "cancelled invalid RVA");
    kani::cover!(absolute && fits(rva) && final_rva == span, "ADDR32NB one above");
    kani::cover!(absolute && fits(rva) && final_rva == -span - 1, "ADDR32NB one below");
    kani::cover!(absolute && final_rva == -span && nb.is_none(), "inclusive lower limit");
}
