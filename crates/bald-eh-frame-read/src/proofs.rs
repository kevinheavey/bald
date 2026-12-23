// zR has one augmentation byte. Both layout bytes precede the alignment
// factors and return register. Check every prefix of a v4 record, with
// one-byte alignment factors and a one- or two-byte register.
#[kani::proof]
#[kani::unwind(5)]
fn version_four_sizes_precede_the_scan_fields() {
    use super::augmentation::{AugmentationScan, CieErrorKind, fde_encoding};

    let mut raw: [u8; 20] = kani::any();
    raw[8..12].copy_from_slice(b"\x04zR\0");
    let word = if kani::any() { 4 } else { 8 };
    let layout = raw[12] == word as u8 && raw[13] == 0;
    raw[14] &= 127;
    raw[15] &= 127;
    let wide = raw[16] >= 128;
    raw[17] &= 127;
    let end = if wide { 20 } else { 19 };
    raw[end - 2] = 1;
    let n = kani::any_where(|n: &usize| *n <= raw.len());
    let gnu = kani::any::<bool>();
    let scan = if gnu { AugmentationScan::All } else { AugmentationScan::UntilFirstR };
    let result = fde_encoding(&raw[..n], word, scan);
    let accept = gnu && layout && n >= end;
    assert!(result.is_ok() == accept);
    match result {
        Ok(value) => assert_eq!(value, raw[end - 1]),
        Err(error) if n > 8 && (!gnu || n >= 14 && !layout) => {
            assert_eq!(error.kind(), CieErrorKind::UnsupportedVersion(4));
            assert_eq!(error.offset(), if gnu { 14 } else { 8 });
        }
        Err(error) => assert_eq!(error.kind(), CieErrorKind::Truncated),
    }
    kani::cover!(accept && wide && word == 8, "extended register");
    kani::cover!(accept && word == 4 && !wide && n == end, "exact ELF32 record");
    kani::cover!(!gnu && layout && n == end, "LLD declines v4");
    kani::cover!(gnu && n == 13, "truncated segment size");
    kani::cover!(gnu && raw[12] == word as u8 && raw[13] > 0 && n == end, "segmented v4");
}

#[kani::proof]
#[kani::unwind(11)]
fn signed_data_alignment_agrees_in_scan_and_replacement() {
    use super::augmentation::{AugmentationScan, CieErrorKind, fde_encoding, replacement_cie};

    // At bit 63 a signed LEB must end in 0 or 0x7f. Compare the
    // replacement parser and the ordinary scanner against that rule.
    let mut full: [u8; 28] = kani::any();
    full[..15].copy_from_slice(&[24, 0, 0, 0, 0, 0, 0, 0, 4, b'z', b'R', 0, 8, 0, 1]);
    for byte in &mut full[15..24] {
        *byte |= 128;
    }
    full[25..27].copy_from_slice(&[16, 1]);
    let scan = fde_encoding(&full, 8, AugmentationScan::All);
    let patch = replacement_cie(&full).map(|cie| cie.fde);
    assert!(patch == scan);
    if matches!(full[24], 0 | 0x7f) {
        assert!(scan == Ok(full[27]));
    } else {
        let error = scan.unwrap_err();
        assert!(error.kind() == CieErrorKind::MalformedLeb128 && error.offset() == 25);
    }
    kani::cover!(full[24] == 0x7f && patch.is_ok(), "negative ten-byte data alignment survives replacement");
}
