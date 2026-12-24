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
        Dialect::Gnu => Ok(scan(src)),
        Dialect::Lld => scan_lld(src),
    }
}

fn scan_lld(src: &[u8]) -> Result<Option<(u64, usize)>, String> {
    if src.first() == Some(&b'$') {
        return Ok(None);
    }
    let end = digit_run(src, ALPHANUMERIC);
    let text = &src[..end];
    let value = if matches!(text.last(), Some(b'h' | b'H')) {
        digits(&text[..end - 1], 16)?
    } else if hex_prefix(text) {
        if text.len() == 2 {
            return Err("hex number has no digits".into());
        }
        digits(&text[2..], 16)?
    } else if let Some(shift) = scale(text.last()) {
        digits(&text[..end - 1], 10)?.wrapping_shl(shift)
    } else {
        digits(text, 10)?
    };
    Ok(Some((value, end)))
}

fn scan(src: &[u8]) -> Option<(u64, usize)> {
    if src.first() == Some(&b'$') {
        return dollar_form(src);
    }
    // The lexer takes the longer token; the two never tie, since one ends
    // in a radix letter and the other cannot.
    let c_form = c_form(src);
    match suffix_form(src) {
        Some(suffix_form) if suffix_form.1 > c_form.1 => Some(suffix_form),
        _ => Some(c_form),
    }
}

/// `$`, hex digits and a multiplier.
fn dollar_form(src: &[u8]) -> Option<(u64, usize)> {
    let end = 1 + digit_run(&src[1..], 16);
    if end == 1 {
        return None;
    }
    let (len, shift) = past_scale(end, scale(src.get(end)));
    if src.get(len).is_some_and(|&b| symbol_char(b)) {
        return None;
    }
    Some((strtoul(&src[1..end], 16).wrapping_shl(shift), len))
}

/// The C forms: `0x` and hex digits, or decimal digits (octal after a leading
/// zero), then a multiplier.
fn c_form(src: &[u8]) -> (u64, usize) {
    let hex = if hex_prefix(src) { digit_run(&src[2..], 16) } else { 0 };
    let (radix, start, end) = if hex > 0 {
        (16, 2, 2 + hex)
    } else {
        let end = digit_run(src, 10);
        (if end > 1 && src[0] == b'0' { 8 } else { 10 }, 0, end)
    };
    let (len, shift) = past_scale(end, scale_or_giga(src.get(end)));
    (strtoul(&src[start..end], radix).wrapping_shl(shift), len)
}

/// The suffix form: hex digits and a radix letter.
fn suffix_form(src: &[u8]) -> Option<(u64, usize)> {
    let len = suffix_len(src);
    if len == 0 {
        return None;
    }
    let digits = len - 1;
    Some((strtoul(&src[..digits], suffix_radix(src[digits])), len))
}

/// Zero without a suffix form. `b` and `d` are hex digits too, so the last of
/// them in the run may be the letter.
fn suffix_len(src: &[u8]) -> usize {
    let run = digit_run(src, 16);
    match src.get(run) {
        Some(b'H' | b'h' | b'X' | b'x' | b'O' | b'o') => run + 1,
        _ => radix_hex_digit(&src[..run]),
    }
}

fn suffix_radix(letter: u8) -> u32 {
    match letter {
        b'H' | b'h' | b'X' | b'x' => 16,
        b'O' | b'o' => 8,
        b'B' | b'b' => 2,
        _ => 10,
    }
}

fn hex_prefix(text: &[u8]) -> bool {
    text.starts_with(b"0x") || text.starts_with(b"0X")
}

/// The shift that a `K` or `M` multiplier stands for.
fn scale(letter: Option<&u8>) -> Option<u32> {
    match letter {
        Some(b'K' | b'k') => Some(10),
        Some(b'M' | b'm') => Some(20),
        _ => None,
    }
}

/// The shift that a multiplier of the C forms stands for.
fn scale_or_giga(letter: Option<&u8>) -> Option<u32> {
    match letter {
        Some(b'G' | b'g') => Some(30),
        _ => scale(letter),
    }
}

/// The end of a number and its shift, given the end of its digits and the
/// shift of the multiplier there.
fn past_scale(end: usize, scale: Option<u32>) -> (usize, u32) {
    match scale {
        Some(shift) => (end + 1, shift),
        None => (end, 0),
    }
}

/// The length of `run` up to its last `b` or `d`, which can end a token of at
/// least two bytes; zero without one.
fn radix_hex_digit(run: &[u8]) -> usize {
    match run.iter().rposition(|b| matches!(b, b'B' | b'b' | b'D' | b'd')) {
        Some(at) if at > 0 => at + 1,
        _ => 0,
    }
}

/// A byte that continues a symbol name in an expression.
fn symbol_char(b: u8) -> bool {
    char::from(b).is_digit(ALPHANUMERIC) || matches!(b, b'_' | b'.' | b'$' | b'\\')
}

/// The radix whose digits are the ASCII letters and digits.
const ALPHANUMERIC: u32 = 36;

/// How many digits in `radix` `text` starts with.
fn digit_run(text: &[u8], radix: u32) -> usize {
    leading_digits(text, radix).1
}

/// The digits in `radix` that `text` starts with: their value, or None when
/// it does not fit in 64 bits, and how many there are.
fn leading_digits(text: &[u8], radix: u32) -> (Option<u64>, usize) {
    let mut value = Some(0);
    let mut len = 0;
    while len < text.len() {
        let Some(digit) = char::from(text[len]).to_digit(radix) else { break };
        value = match value {
            Some(value) => append(value, radix, digit),
            None => None,
        };
        len += 1;
    }
    (value, len)
}

fn append(value: u64, radix: u32, digit: u32) -> Option<u64> {
    value.checked_mul(u64::from(radix))?.checked_add(u64::from(digit))
}

/// GNU's `bfd_scan_vma` is `strtoul`, which reads the digits valid in
/// `radix`, up to the first that is not (`12b` is 1), and saturates at the
/// largest value.
fn strtoul(text: &[u8], radix: u32) -> u64 {
    leading_digits(text, radix).0.unwrap_or(u64::MAX)
}

/// The value of `text`'s digits in `radix`; zero for none.
fn digits(text: &[u8], radix: u32) -> Result<u64, String> {
    let (value, len) = leading_digits(text, radix);
    if len < text.len() {
        return Err(malformed(text));
    }
    value.ok_or_else(|| overflow(text))
}

fn overflow(text: &[u8]) -> String {
    format!("number `{}` does not fit in 64 bits", String::from_utf8_lossy(text))
}

fn malformed(text: &[u8]) -> String {
    format!("malformed number `{}`", String::from_utf8_lossy(text))
}

#[cfg(test)]
mod tests {
    use super::scan;

    fn value(text: &str) -> Option<(u64, usize)> {
        scan(text.as_bytes())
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
        assert_eq!(scan(b"18446744073709551616"), Some((u64::MAX, 20)));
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
        assert_eq!(scan(b"0x10000000000000000"), Some((u64::MAX, 19)));
        assert_eq!(scan(b"10000000000000000000000h"), Some((u64::MAX, 24)));
        assert!(super::scan_for(b"0x10000000000000000", super::Dialect::Lld).is_err());
    }
}
