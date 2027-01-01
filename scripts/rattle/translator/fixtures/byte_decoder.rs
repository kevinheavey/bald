//! The extracted decoder is always read from the locked release source.
//! A successful verdict covers this library and driver in isolation.
use octets::{decode, decode_lossy};

fn show(bytes: &[u8]) {
    let (scalar, consumed) = decode(bytes);
    let (lossy, width) = decode_lossy(bytes);
    assert_eq!(lossy, scalar.unwrap_or('\u{FFFD}'));
    assert_eq!(width, consumed);
    assert_eq!(width == 0, bytes.is_empty());
    assert!(width <= bytes.len());
    match scalar {
        Some(c) => println!("{} {consumed}", c as u32),
        None => println!("- {consumed}"),
    }
}

fn main() {
    let mut count = 0;
    let mut truncated = 0;
    for cp in 0..0x110000u32 {
        if let Some(c) = char::from_u32(cp) {
            let mut data = [0u8; 4];
            let text = c.encode_utf8(&mut data);
            let bytes = text.as_bytes();
            let (got, n) = decode(bytes);
            assert!(got == Some(c));
            assert_eq!(n, bytes.len());
            assert_eq!(decode_lossy(bytes), (c, n));
            count += 1;
            for len in 1..bytes.len() {
                let (partial, used) = decode(&bytes[..len]);
                assert!(partial.is_none());
                assert_eq!(used, len);
                assert_eq!(decode_lossy(&bytes[..len]), ('\u{FFFD}', len));
                truncated += 1;
            }
        }
    }
    assert_eq!(count, 0x110000 - 0x800);
    println!("scalars {count} truncated {truncated}");
    show(&[]);
    for high in 0..256u32 {
        show(&[high as u8]);
        for low in 0..256u32 {
            show(&[high as u8, low as u8]);
        }
    }
    // Sweep the transitions around the overlong, surrogate and maximum
    // scalar boundaries, both with and without a bad continuation.
    for b in 0..256u32 {
        let byte = b as u8;
        for lead in [0xE0, 0xED] {
            show(&[lead, byte, 0x80]);
            show(&[lead, byte, 0x7F]);
        }
        for lead in [0xF0, 0xF4, 0xF5] {
            show(&[lead, byte, 0xBF, 0xBF]);
            show(&[lead, byte, 0xBF, 0xFF]);
        }
    }
}
