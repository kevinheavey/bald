//! The integer literals of a linker script expression, spelled every way
//! GNU ld's lexer (`ldlex.l`) spells them: C's `0x1f` and `017`, a `$1f`
//! hex prefix, an assembler-style radix suffix (`1fh`, `17o`, `101b`,
//! `10d`, `1fx`), and a `K`/`M` multiplier on the C and `$` forms. bald
//! also takes a `G` multiplier on the C forms.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dialect {
    Gnu,
    Lld,
}

/// The number at the start of `src`, which begins with a digit or `$`: its
/// value and length. None when `src` is a `$` that starts a symbol name
/// instead, which ld decides by which reading is longer.
pub fn scan_for(src: &[u8], dialect: Dialect) -> Result<Option<(u64, usize)>, String> {
    match dialect {
        Dialect::Gnu => scan(src),
        Dialect::Lld => scan_lld(src),
    }
}

fn scan_lld(src: &[u8]) -> Result<Option<(u64, usize)>, String> {
    if src.first() == Some(&b'$') {
        return Ok(None);
    }
    let end = src.iter().take_while(|b| b.is_ascii_alphanumeric()).count();
    let text = &src[..end];
    let value = if matches!(text.last(), Some(b'h' | b'H')) {
        digits(&text[..end - 1], 16)?
    } else if text.starts_with(b"0x") || text.starts_with(b"0X") {
        if text.len() == 2 {
            return Err("hex number has no digits".into());
        }
        digits(&text[2..], 16)?
    } else {
        let (text, shift) = match text.last() {
            Some(b'K' | b'k') => (&text[..end - 1], 10),
            Some(b'M' | b'm') => (&text[..end - 1], 20),
            _ => (text, 0),
        };
        digits(text, 10)?.wrapping_shl(shift)
    };
    Ok(Some((value, end)))
}

pub(crate) fn scan(src: &[u8]) -> Result<Option<(u64, usize)>, String> {
    let hex_end = |from: usize| from + src[from..].iter().take_while(|b| b.is_ascii_hexdigit()).count();
    if src.first() == Some(&b'$') {
        let end = hex_end(1);
        if end == 1 {
            return Ok(None);
        }
        let (len, shift) = match src.get(end) {
            Some(b'K' | b'k') => (end + 1, 10),
            Some(b'M' | b'm') => (end + 1, 20),
            _ => (end, 0),
        };
        if src.get(len).is_some_and(|&b| symbol_char(b)) {
            return Ok(None);
        }
        return Ok(Some((gnu_digits(&src[1..end], 16)? << shift, len)));
    }
    // The C forms: `0x` and hex digits, or decimal digits (octal after a
    // leading zero), then a multiplier.
    let hex = (src.starts_with(b"0x") || src.starts_with(b"0X")) && src.get(2).is_some_and(u8::is_ascii_hexdigit);
    let (radix, start, end) = if hex {
        (16, 2, hex_end(2))
    } else {
        let end = src.iter().take_while(|b| b.is_ascii_digit()).count();
        (10, 0, end)
    };
    let (c_len, shift) = match src.get(end) {
        Some(b'K' | b'k') => (end + 1, 10),
        Some(b'M' | b'm') => (end + 1, 20),
        Some(b'G' | b'g') => (end + 1, 30),
        _ => (end, 0),
    };
    // The suffix form: hex digits and a radix letter. `b` and `d` are hex
    // digits too, so the last of them in the run may be the letter.
    let run = hex_end(0);
    let suffix_len = match src.get(run) {
        Some(b'H' | b'h' | b'X' | b'x' | b'O' | b'o') => run + 1,
        _ => (2..=run).rev().find(|&k| matches!(src[k - 1], b'B' | b'b' | b'D' | b'd')).unwrap_or(0),
    };
    // The lexer takes the longer token; the two never tie, since one ends
    // in a radix letter and the other cannot.
    if suffix_len > c_len {
        let radix = match src[suffix_len - 1] {
            b'H' | b'h' | b'X' | b'x' => 16,
            b'O' | b'o' => 8,
            b'B' | b'b' => 2,
            _ => 10,
        };
        // As ld's strtoul reads it: the digits valid in that radix, up to
        // the first that is not (`12b` is 1).
        let text = &src[..suffix_len - 1];
        let valid = text.iter().take_while(|&&b| is_digit(b, radix)).count();
        return Ok(Some((gnu_digits(&text[..valid], radix)?, suffix_len)));
    }
    let text = &src[start..end];
    let value = if radix == 10 && text.len() > 1 && text[0] == b'0' {
        let valid = text.iter().take_while(|&&byte| is_digit(byte, 8)).count();
        gnu_digits(&text[..valid], 8)?
    } else {
        gnu_digits(text, radix)?
    };
    Ok(Some((value << shift, c_len)))
}

/// A byte that continues a symbol name in an expression.
fn symbol_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$' | b'\\')
}

fn is_digit(b: u8, radix: u32) -> bool {
    (b as char).is_digit(radix)
}

/// GNU's `bfd_scan_vma` is `strtoul`, which saturates at the largest value.
fn gnu_digits(text: &[u8], radix: u32) -> Result<u64, String> {
    checked_digits(text, radix).map(|value| value.unwrap_or(u64::MAX))
}

/// The value of `text`'s digits in `radix`; zero for none.
fn digits(text: &[u8], radix: u32) -> Result<u64, String> {
    checked_digits(text, radix)?.ok_or_else(|| overflow(text))
}

#[inline(always)]
fn overflow(text: &[u8]) -> String {
    format!("number `{}` does not fit in 64 bits", String::from_utf8_lossy(text))
}

#[inline(always)]
fn malformed(text: &str) -> String {
    format!("malformed number `{text}`")
}

/// None when the digits overflow 64 bits.
fn checked_digits(text: &[u8], radix: u32) -> Result<Option<u64>, String> {
    let text = std::str::from_utf8(text).map_err(|_| "malformed number".to_string())?;
    if text.is_empty() {
        return Ok(Some(0));
    }
    if !text.bytes().all(|b| is_digit(b, radix)) {
        return Err(malformed(text));
    }
    Ok(u64::from_str_radix(text, radix).ok())
}

#[cfg(test)]
mod tests {
    use super::scan;

    fn value(text: &str) -> Option<(u64, usize)> {
        scan(text.as_bytes()).unwrap()
    }

    #[test]
    fn spellings_read_as_gnu_ld_reads_them() {
        for (text, expected) in [
            ("1000h", 0x1000),
            ("1fH", 0x1f),
            ("10x", 0x10),
            ("$100", 0x100),
            ("$ff", 0xff),
            ("$10K", 0x4000),
            ("10b", 2),
            ("12b", 1),
            ("17o", 15),
            ("99o", 0),
            ("10d", 10),
            ("1fd", 1),
            ("1H", 1),
            ("0x10M", 0x100_0000),
            ("0x1fk", 0x7c00),
            ("10k", 0x2800),
            ("010", 8),
            ("42", 42),
        ] {
            assert_eq!(value(text), Some((expected, text.len())), "{text}");
        }
    }

    #[test]
    fn lld_consumes_the_token_and_checks_overflow_before_scaling() {
        use super::scan_lld;
        assert_eq!(scan_lld(b"0x3f+"), Ok(Some((63, 4))));
        assert_eq!(scan_lld(b"3fH;"), Ok(Some((63, 3))));
        assert_eq!(scan_lld(b"09K+"), Ok(Some((9 << 10, 3))));
        assert_eq!(scan_lld(b"12m)"), Ok(Some((12 << 20, 3))));
        assert_eq!(scan_lld(b"18446744073709551615"), Ok(Some((u64::MAX, 20))));
        assert!(scan_lld(b"18446744073709551616K").is_err());
        assert_eq!(scan(b"18446744073709551616"), Ok(Some((u64::MAX, 20))));
    }

    #[test]
    fn longer_readings_win() {
        // `0x` is a suffix-form token, but `0x10` is longer.
        assert_eq!(value("0x10h"), Some((0x10, 4)));
        assert_eq!(value("10dK"), Some((10, 3)));
        // A `$` that runs on into a name is that name.
        assert_eq!(value("$1fh"), None);
        assert_eq!(value("$x"), None);
        assert_eq!(value("$"), None);
    }

    #[test]
    fn gnu_overflow_saturates_and_lld_overflow_is_an_error() {
        assert_eq!(scan(b"0x10000000000000000"), Ok(Some((u64::MAX, 19))));
        assert_eq!(scan(b"10000000000000000000000h"), Ok(Some((u64::MAX, 24))));
        assert!(super::scan_for(b"0x10000000000000000", super::Dialect::Lld).is_err());
    }
}

#[cfg(kani)]
mod proofs;
