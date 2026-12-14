use super::{Endian, Entry, records};
fn one(wide: bool) {
    let mut data: [u8; 24] = kani::any();
    let n = usize::from(kani::any::<u8>() % 25);
    let big: bool = kani::any();
    if wide {
        data[..4].fill(255);
    }
    let read4 = |at: usize| {
        let bytes = data[at..at + 4].try_into().unwrap();
        if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) }
    };
    let read8 = |at: usize| {
        let bytes = data[at..at + 8].try_into().unwrap();
        if big { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) }
    };
    let initial = read4(0);
    if !wide {
        kani::assume(initial != u32::MAX);
    }
    let mut it = records(&data[..n], if big { Endian::Big } else { Endian::Little });
    let first = it.next();
    if n < 4 {
        let zero = data[..n].iter().all(|&b| b == 0);
        assert_eq!(first.is_none(), zero);
        if !zero {
            assert!(first.unwrap().is_err());
        }
        assert!(it.next().is_none());
        return;
    }
    if initial == 0 {
        assert!(matches!(first, Some(Ok(Entry::Terminator { offset: 0 }))));
        assert_eq!(it.offset, 4);
        if n >= 8 && read4(4) == 0 {
            assert!(matches!(it.next(), Some(Ok(Entry::Terminator { offset: 4 }))));
        }
        return;
    }
    let (prefix, id, len) = if wide { (12, 8, read8(4)) } else { (4, 4, u64::from(initial)) };
    let valid = len >= id && u128::from(len) + prefix <= n as u128;
    assert_eq!(first.unwrap().is_ok(), valid);
    if let Ok(Entry::Record(r)) = first.unwrap() {
        assert_eq!(r.offset(), 0);
        assert_eq!(r.end(), prefix as usize + len as usize);
        assert_eq!(r.id(), if wide { read8(12) } else { u64::from(read4(4)) });
        assert_eq!(r.body().len(), (len - id) as usize);
        assert_eq!(it.offset, r.end());
        kani::cover!(r.end() == n && big, "exact big-endian extent");
    } else {
        assert!(!valid);
        assert!(it.next().is_none());
    }
}
#[kani::proof]
#[kani::unwind(5)]
fn dwarf32() {
    one(false);
}
#[kani::proof]
#[kani::unwind(5)]
fn dwarf64() {
    one(true);
}

#[kani::proof]
#[kani::unwind(5)]
fn mixed_formats_advance_to_the_terminator_or_fail_once() {
    use super::Format;
    let (big, narrow_id, wide_id, wide_length): (bool, u32, u64, u64) = kani::any();
    // A six-byte DWARF32 payload followed by an unaligned extended
    // record with up to two body bytes. Include impossible 64-bit ends.
    let mut bytes: [u8; 36] = kani::any();
    let put32 = |n: u32| if big { n.to_be_bytes() } else { n.to_le_bytes() };
    let put64 = |n: u64| if big { n.to_be_bytes() } else { n.to_le_bytes() };
    bytes[..4].copy_from_slice(&put32(6));
    bytes[4..8].copy_from_slice(&put32(narrow_id));
    bytes[10..14].fill(255);
    bytes[14..22].copy_from_slice(&put64(wide_length));
    bytes[22..30].copy_from_slice(&put64(wide_id));
    let end = 22u128 + u128::from(wide_length);
    let length = if (8..=10).contains(&wide_length) {
        bytes[end as usize..end as usize + 4].fill(0);
        end as usize + 4
    } else {
        32
    };
    let n = kani::any_where(|n: &usize| *n <= length);
    let mut it = records(&bytes[..n], if big { Endian::Big } else { Endian::Little });
    let initial = it.next();
    if n < 10 {
        let padding = n == 0 || (big && n < 4);
        assert!(initial.is_none() == padding);
        assert!(padding || matches!(initial, Some(Err(_))));
        assert!(it.next().is_none());
        return;
    }
    let Some(Ok(Entry::Record(a))) = initial else { panic!("missing short record") };
    assert!(a.format() == Format::Dwarf32 && a.offset() == 0 && a.end() == 10 && it.offset == 10);
    assert!(a.id_offset() == 4 && a.id() == u64::from(narrow_id) && a.body().len() == 2);
    let second = it.next();
    if n == 10 {
        assert!(second.is_none());
        return;
    }
    if wide_length < 8 || end > n as u128 {
        assert!(matches!(second, Some(Err(_))) && it.next().is_none());
        kani::cover!(n >= 22 && wide_length == u64::MAX, "extended length overflow");
        kani::cover!(n == 29 && wide_length == 8, "truncated wide ID");
        return;
    }
    let Some(Ok(Entry::Record(b))) = second else { panic!("missing extended record") };
    assert!(b.format() == Format::Dwarf64 && b.offset() == 10 && b.end() == end as usize && it.offset == end as usize);
    assert!(b.id_offset() == 22 && b.id() == wide_id && b.body().len() == wide_length as usize - 8);
    let last = it.next();
    if n == length {
        assert!(matches!(last,Some(Ok(Entry::Terminator{offset})) if offset==end as usize));
        assert!(it.offset == length);
        kani::cover!(big && wide_id > u64::from(u32::MAX), "full-width big endian ID");
        kani::cover!(!big && wide_length == 10, "little endian terminator");
    } else {
        assert!(last.is_none());
        kani::cover!(n + 1 == length, "partial zero terminator is padding");
    }
    assert!(it.next().is_none());
}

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
