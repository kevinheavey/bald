//! Compare the full Debug spelling of every Unicode scalar with the
//! selected Rust dependency. No hash, Unicode library or classification
//! made by the client serves as an oracle for the projected formatter.
use bstr::{BStr, BString};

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
        let view = BStr::new(bytes);
        let owner = BString::from(bytes);
        let spelling = format!("{view:?}");
        assert_eq!(spelling, format!("{owner:?}"));
        println!("{block} {spelling}");
    }
    assert_eq!(count, 0x110000 - 0x800);
}
