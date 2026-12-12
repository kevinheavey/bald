use bald_script_number::{Dialect, scan_for};

#[test]
fn dollar_hex_is_a_symbol_in_lld() {
    assert_eq!(scan_for(b"$ff", Dialect::Gnu), Ok(Some((255, 3))));
    assert_eq!(scan_for(b"$ff", Dialect::Lld), Ok(None));
}

#[test]
fn lld_suffix_multiplication_wraps_after_checked_initial_digits() {
    for suffix in ['K', 'k', 'M', 'm'] {
        let shift = if suffix.eq_ignore_ascii_case(&'k') { 10 } else { 20 };
        for value in [(u64::MAX >> shift), (u64::MAX >> shift) + 1, u64::MAX] {
            let text = format!("{value}{suffix}");
            assert_eq!(scan_for(text.as_bytes(), Dialect::Lld).unwrap(), Some((value << shift, text.len())));
            assert_eq!(scan_for(text.as_bytes(), Dialect::Gnu).unwrap(), Some((value << shift, text.len())));
        }
        assert!(scan_for(format!("18446744073709551616{suffix}").as_bytes(), Dialect::Lld).is_err());
    }
    assert_eq!(scan_for(b"18446744073709551615", Dialect::Lld).unwrap(), Some((u64::MAX, 20)));
    assert!(scan_for(b"18446744073709551616", Dialect::Lld).is_err());
}
