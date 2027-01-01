//! Check the public ASCII queries and both UTF-8 error fields at every
//! byte alignment, including false starts, resumptions and truncated tails.
use bstr::ByteSlice;

fn check(bytes: &[u8]) -> usize {
    let first = bytes.iter().position(|&b| b >= 128);
    assert_eq!(bytes.find_non_ascii_byte(), first);
    assert_eq!(ByteSlice::is_ascii(bytes), first.is_none());
    let valid = std::str::from_utf8(bytes);
    assert_eq!(bytes.is_utf8(), valid.is_ok());
    match (valid, bytes.to_str()) {
        (Ok(original), Ok(text)) => {
            assert_eq!(original, text);
            assert_eq!(text.as_ptr(), bytes.as_ptr());
            bytes.len()
        }
        (Err(standard), Err(actual)) => {
            assert_eq!(actual.valid_up_to(), standard.valid_up_to());
            assert_eq!(actual.error_len(), standard.error_len());
            actual.valid_up_to()
        }
        _ => panic!("different validation decisions"),
    }
}

fn main() {
    let mut storage = [b'.'; 224];
    for start in 0..32 {
        for len in 0..=161 {
            let bytes = &mut storage[start..start + len];
            assert_eq!(check(bytes), len);
            let mut sum = 0;
            for at in 0..len {
                bytes[at] = 128 + ((at + len + start) % 128) as u8;
                let position = check(bytes);
                assert_eq!(position, at);
                sum += position;
                bytes[at] = b'.';
            }
            println!("{start} {len} {sum}");
        }
    }
    for at in 0..160 {
        let bytes = &mut storage[..192];
        for mark in ["¢", "界", "🦀"] {
            let units = mark.as_bytes();
            bytes[at..at + units.len()].copy_from_slice(units);
            for cut in 1..units.len() {
                assert_eq!(check(&bytes[..at + cut]), at);
            }
            assert_eq!(check(bytes), 192);
            bytes[191] = 0xf5;
            assert_eq!(check(bytes), 191);
            bytes[191] = b'.';
            bytes[at..at + units.len()].fill(b'.');
        }
        println!("resume {at}");
    }
    for b in 0..=255u8 {
        storage[191] = b;
        let first = if b < 128 { None } else { Some(191) };
        assert_eq!(ByteSlice::is_ascii(&storage), b < 128);
        assert_eq!(storage.find_non_ascii_byte(), first);
        let count = check(&storage);
        println!("{b} {count}");
    }
}
