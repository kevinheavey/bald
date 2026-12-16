// The rewrite receives a complete CIE with only DW_CFA_nop instructions.
// Any diagnostic, even one from a skipped error path, fails the proof.
#[allow(dead_code, reason = "called through kani::stub")]
mod diagnostics {
    pub(super) fn reject(_: &'static str) -> anyhow::Error {
        panic!("valid augmentation rejected")
    }
    pub(super) fn message(_: String) -> anyhow::Error {
        panic!("unexpected CFI diagnostic")
    }
    pub(super) fn format(_: std::fmt::Arguments<'_>) -> String {
        panic!("unexpected formatting")
    }
    pub(super) fn integer(_: std::num::TryFromIntError, _: &'static str) -> anyhow::Error {
        panic!("unexpected length overflow")
    }
    pub(super) fn drop(_: &mut anyhow::Error) {
        panic!("unexpected error")
    }
}

// Existing zR records never need to grow an augmentation. Check the
// exact cursor supplied to the independent CFI scanner for the NOP tail.
#[allow(dead_code, reason = "Kani substitution")]
fn unexpected_insert(_: &mut super::Record, _: super::Augmentation, _: usize, _: usize, _: usize, _: u8) {
    panic!("unexpected insertion")
}

#[allow(dead_code, reason = "Kani substitution")]
fn nops(bytes: &[u8], at: usize, _: usize) -> anyhow::Result<Vec<usize>> {
    if bytes.len() == 28 {
        assert_eq!(at, 28);
        return Ok(Vec::new());
    }
    let register = if bytes[8] == 4 { 16 } else { 14 };
    let wide = bytes[8] != 1 && bytes[register] >= 128;
    assert_eq!(at, register + 3 + usize::from(wide));
    Ok(Vec::new())
}

#[kani::stub(super::insert_encoding, unexpected_insert)]
#[kani::stub(super::cfi::locations, nops)]
#[kani::proof]
#[kani::stub(bald_error::implementation::missing, diagnostics::reject)]
#[kani::stub(bald_error::implementation::literal, diagnostics::reject)]
#[kani::stub(bald_error::implementation::message, diagnostics::message)]
#[kani::stub(bald_error::implementation::integer_context, diagnostics::integer)]
#[kani::stub(std::fmt::format, diagnostics::format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, diagnostics::drop)]
#[kani::unwind(5)]
fn cie_rewrite_changes_exactly_the_fde_encoding() {
    let mut raw: [u8; 20] = kani::any();
    let version = raw[8];
    kani::assume(matches!(version, 1 | 3 | 4));
    let address = super::AddressWidth::from_elf32(kani::any());
    let word = address as usize;
    let big = kani::any::<bool>();
    raw[..4].copy_from_slice(&if big { 16u32.to_be_bytes() } else { 16u32.to_le_bytes() });
    raw[4..8].fill(0);
    raw[9..12].copy_from_slice(b"zR\0");
    let layout_ok = version != 4 || (raw[12] == word as u8 && raw[13] == 0);
    let code = if version == 4 { 14 } else { 12 };
    raw[code] &= 127;
    raw[code + 1] &= 127;
    let wide = version != 1 && raw[code + 2] >= 128;
    raw[code + 3] &= 127;
    let fde = code + if wide { 5 } else { 4 };
    raw[fde - 1] = 1;
    raw[fde + 1..].fill(0);
    let original = raw[fde];
    let width = match original & 127 {
        0 | 8 => word,
        2 | 10 => 2,
        3 | 11 => 4,
        4 | 12 => 8,
        _ => 0,
    };
    let Ok(result) = super::cie(&raw, address, big) else { panic!("unexpected rejection") };
    let convert = layout_ok && width > 0;
    assert!(result.is_some() == convert);
    kani::cover!(!layout_ok && width != 0, "unsupported v4 layout skips conversion");
    kani::cover!(layout_ok && original == 0x1b, "relative encoding preserved");
    if let Some(cie) = result {
        let relative = match original {
            0 | 128 => (original & 128) + if word == 8 { 0x1c } else { 0x1b },
            _ => original + 0x10,
        };
        let bytes = &cie.record.bytes;
        assert_eq!(cie.encoding, relative);
        assert!(cie.augmentation == super::Augmentation::ExistingZ);
        assert!(cie.record.insertions.is_empty());
        assert_eq!(cie.width, width);
        assert_eq!(cie.record.width, width);
        assert_eq!(cie.record.signed, relative & 8 != 0);
        assert!(cie.record.fields.is_empty());
        assert_eq!(bytes.len(), raw.len());
        assert_eq!(bytes[fde], relative);
        let probe = kani::any_where(|n: &usize| *n < raw.len());
        assert_eq!(bytes[probe], if probe == fde { relative } else { raw[probe] });
        assert_eq!(cie.record.offset(probe), probe);
        kani::cover!(version == 4 && word == 4 && original == 128 && big, "big-endian v4 indirect native");
        kani::cover!(version == 4 && word == 8 && wide && width == 2, "two-byte register in v4");
        kani::cover!(version == 1 && raw[14] >= 128 && width == 8, "v1 high return register");
        kani::cover!(version == 3 && wide && width == 4, "v3 extended register");
    }
}

#[kani::stub(super::insert_encoding, unexpected_insert)]
#[kani::stub(super::cfi::locations, nops)]
#[kani::proof]
#[kani::stub(bald_error::implementation::missing, diagnostics::reject)]
#[kani::stub(bald_error::implementation::literal, diagnostics::reject)]
#[kani::stub(bald_error::implementation::message, diagnostics::message)]
#[kani::stub(bald_error::implementation::integer_context, diagnostics::integer)]
#[kani::stub(std::fmt::format, diagnostics::format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, diagnostics::drop)]
#[kani::unwind(11)]
fn conversion_preserves_signed_data_alignment() {
    // A ten-byte data alignment ends with one bit and its sign
    // extension. Conversion must pass over it without changing it.
    let mut full: [u8; 28] = kani::any();
    full[..15].copy_from_slice(&[24, 0, 0, 0, 0, 0, 0, 0, 4, b'z', b'R', 0, 8, 0, 1]);
    for byte in &mut full[15..24] {
        *byte |= 128;
    }
    full[24] = if kani::any() { 0x7f } else { 0 };
    full[25..].copy_from_slice(&[16, 1, 0]);
    let Ok(Some(plan)) = super::cie(&full, super::AddressWidth::Bits64, false) else {
        panic!("valid data alignment rejected")
    };
    full[27] = 0x1c;
    let probe = kani::any_where(|p: &usize| *p < full.len());
    assert!(plan.encoding == 0x1c && plan.record.bytes.len() == full.len());
    assert!(plan.record.bytes[probe] == full[probe]);
    kani::cover!(full[24] == 0x7f && plan.encoding == 0x1c, "negative ten-byte data alignment before conversion");
}
