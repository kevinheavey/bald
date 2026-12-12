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
