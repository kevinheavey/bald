//! `--build-id=0x...`, whose value is the ID itself.

/// The bytes that hexadecimal digits spell, at least one. GNU ld skips `-` and `:` between them.
pub fn bytes(style: &str) -> Option<Vec<u8>> {
    let digits = style.strip_prefix("0x")?.as_bytes();
    let mut bytes = Vec::new();
    let mut at = 0;
    while at < digits.len() {
        let digit = digits[at];
        if digit == b'-' || digit == b':' {
            at += 1;
            continue;
        }
        if at + 1 == digits.len() {
            return None;
        }
        let (Some((_, high)), Some((low, _))) = (nibble(digit), nibble(digits[at + 1])) else { return None };
        bytes.push(high | low);
        at += 2;
    }
    if bytes.is_empty() { None } else { Some(bytes) }
}

/// The value of a digit at the end and at the start of a byte.
fn nibble(digit: u8) -> Option<(u8, u8)> {
    Some(match digit {
        b'0' => (0x0, 0x0),
        b'1' => (0x1, 0x10),
        b'2' => (0x2, 0x20),
        b'3' => (0x3, 0x30),
        b'4' => (0x4, 0x40),
        b'5' => (0x5, 0x50),
        b'6' => (0x6, 0x60),
        b'7' => (0x7, 0x70),
        b'8' => (0x8, 0x80),
        b'9' => (0x9, 0x90),
        b'a' | b'A' => (0xa, 0xa0),
        b'b' | b'B' => (0xb, 0xb0),
        b'c' | b'C' => (0xc, 0xc0),
        b'd' | b'D' => (0xd, 0xd0),
        b'e' | b'E' => (0xe, 0xe0),
        b'f' | b'F' => (0xf, 0xf0),
        _ => return None,
    })
}
