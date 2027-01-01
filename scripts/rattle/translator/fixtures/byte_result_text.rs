//! Compare the standard Result formatter after a checked byte conversion.
//! Print every scalar, including characters that changed Unicode category.
use bstr::ByteSlice;
use std::cell::Cell;

fn counted<'a>(bytes: &'a [u8], n: &Cell<usize>) -> &'a [u8] {
    n.set(n.get() + 1);
    bytes
}

fn main() {
    let mut count = 0;
    for block in 0..272u32 {
        let mut text = String::new();
        for offset in 0..4096 {
            if let Some(c) = char::from_u32((block << 12) + offset) {
                text.push(c);
                count += 1;
            }
        }
        let bytes = text.as_bytes();
        println!("{block} {:?}", bytes.to_str());
    }
    assert_eq!(count, 1_112_064);
    let calls = Cell::new(0);
    for byte in 0..=255u8 {
        let data = [b'\'', b'"', 0, 0xe2, byte, 0xa1, b'\\', b'\n'];
        let message = format!("{0:?} {0:#?}", counted(&data, &calls).to_str());
        assert_eq!(calls.get(), byte as usize + 1);
        println!("{byte} {:?}", message.as_bytes());
    }
}
