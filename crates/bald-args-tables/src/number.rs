//! Numbers in the spellings that GNU ld and LLD read alike.

/// Decimal digits without a leading zero, or hexadecimal digits after `0x`.
pub fn number(text: &str) -> Option<u64> {
    match hexadecimal(text) {
        Some(hex) => digits(hex, 16),
        // Both linkers read more digits after a zero as octal.
        None if text.starts_with('0') && text != "0" => None,
        None => digits(text, 10),
    }
}

/// An address after `-Ttext-segment`, which is hexadecimal without `0x` too.
pub fn address(text: &str) -> Option<u64> {
    digits(hexadecimal(text).unwrap_or(text), 16)
}

fn hexadecimal(text: &str) -> Option<&str> {
    match text.strip_prefix("0x") {
        Some(hex) => Some(hex),
        None => text.strip_prefix("0X"),
    }
}

fn digits(text: &str, radix: u32) -> Option<u64> {
    // Rust allows a sign here.
    if text.starts_with('+') { None } else { u64::from_str_radix(text, radix).ok() }
}
