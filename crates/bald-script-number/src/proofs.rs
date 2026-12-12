#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii)]
#[kani::stub(super::malformed, invalid_text)]
#[kani::stub(super::overflow, error_text)]
#[kani::unwind(6)]
fn lld_literal_boundaries() {
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a < 10 && b < 16);
    let x = b'0' + a;
    let y = if b < 10 { b'0' + b } else { b'a' + b - 10 };
    let hexadecimal = 16 * u64::from(a) + u64::from(b);
    let read = |text: &[u8]| super::scan_lld(text).unwrap().unwrap();
    if kani::any() {
        assert_eq!(read(&[b'0', b'x', x, y, b'+']), (hexadecimal, 4));
    } else {
        assert_eq!(read(&[x, y, b'H', b';']), (hexadecimal, 3));
    }
    kani::cover!(b == 15, "hexadecimal digit");
}
#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii)]
#[kani::stub(super::malformed, invalid_text)]
#[kani::stub(super::overflow, error_text)]
#[kani::unwind(6)]
fn decimal_scales() {
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a < 10 && b < 10);
    let (suffix, factor, len) = match kani::any::<u8>() {
        0 => (b'K', 1024, 3),
        1 => (b'm', 1048576, 3),
        _ => (b')', 1, 2),
    };
    let text = [b'0' + a, b'0' + b, suffix, b'+'];
    assert_eq!(super::scan_lld(&text).unwrap(), Some((u64::from(10 * a + b) * factor, len)));
    assert!(super::scan_lld(b"0x+").is_err());
    kani::cover!(a == 0 && b == 9 && len == 2, "leading zero stays decimal");
}
// Vary the final digit of a 20-digit number straddling u64::MAX.
#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii)]
#[kani::stub(super::malformed, invalid_text)]
#[kani::stub(super::overflow, error_text)]
#[kani::unwind(22)]
fn checked_decimal_limit() {
    let digit: u8 = kani::any();
    kani::assume(digit < 10);
    let mut text = *b"18446744073709551610";
    text[19] += digit;
    let lld = super::digits(&text, 10);
    let gnu = super::gnu_digits(&text, 10).unwrap();
    assert_eq!(lld.is_ok(), digit <= 5);
    if let Ok(value) = lld {
        assert_eq!(value, u64::MAX - 5 + u64::from(digit));
        assert_eq!(value, gnu);
    } else {
        assert_eq!(gnu, u64::MAX);
    }
    kani::cover!(digit == 6, "first overflow rejected by LLD and saturated by GNU");
}

// Only used for messages on the rejected path.
#[allow(dead_code, reason = "called through kani::stub")]
fn error_text(_: &[u8]) -> String {
    String::new()
}

#[allow(dead_code, reason = "called through kani::stub")]
fn invalid_text(_: &str) -> String {
    String::new()
}

// The generated literals are ASCII. Assert that precondition before
// skipping the library's general UTF-8 validator.
#[allow(dead_code, reason = "called through kani::stub")]
fn ascii(bytes: &[u8]) -> Result<&str, std::str::Utf8Error> {
    assert!(bytes.iter().all(u8::is_ascii));
    // SAFETY: Every ASCII byte is a valid single-byte UTF-8 code point.
    Ok(unsafe { std::str::from_utf8_unchecked(bytes) })
}
