//! Byte values, formatting, search and ownership. Compare addresses only
//! within a process, including the pointer of an empty interior slice.
use bstr::{BStr, BString, ByteSlice, ByteVec};
use std::borrow::Cow;

fn observe(input: &[u8]) {
    let view = BStr::new(input);
    assert_eq!(view.as_ptr(), input.as_ptr());
    assert_eq!(view.len(), input.len());
    let owned = BString::from(view);
    assert_eq!(view, owned);
    assert_eq!(owned, view);
    assert_eq!(owned, input);
    assert_eq!(input, owned);
    assert_eq!(&owned, input);
    assert_eq!(input, &owned);
    assert_eq!(&owned, view);
    assert_eq!(view, &owned);
    assert_eq!(PartialOrd::partial_cmp(&&owned, &input), Some(std::cmp::Ordering::Equal));
    assert_eq!(view, input);
    assert_eq!(input, view);
    println!("bytes {:?} {:?} {:*>7} {:^6} {:<8}", input, view, view, owned, view);
    let expected: BString = view.to_owned();
    assert_eq!(owned, expected);
    let escaped = input.escape_bytes().to_string();
    assert_eq!(Vec::unescape_bytes(&escaped), input);
    let lossy = input.to_str_lossy();
    println!("utf8 {:?} {:?} {} {}", input.to_str(), lossy.as_bytes(), matches!(lossy, Cow::Borrowed(_)), escaped);
    let as_text: Result<&str, _> = view.try_into();
    assert_eq!(as_text, input.to_str());
    if let Ok(s) = as_text {
        assert_eq!(s.as_ptr(), input.as_ptr());
        assert_eq!(s, owned);
        assert_eq!(&owned, s);
        assert_eq!(s, &owned);
        assert_eq!(s < &owned, s.as_bytes() < input);
        assert_eq!(&owned < s, input < s.as_bytes());
        assert_eq!(view, s);
    }
    let ptr = owned.as_ptr();
    match String::try_from(owned) {
        Ok(text) => {
            if !text.is_empty() {
                assert_eq!(text.as_ptr(), ptr);
            }
            assert_eq!(text.as_bytes(), input);
        }
        Err(error) => {
            assert_eq!(error.as_bytes(), input);
            assert_eq!(error.as_bytes().as_ptr(), ptr);
            println!("invalid {:?}", error.utf8_error());
        }
    }
    let mut bytes = Vec::with_capacity(input.len() + 8);
    bytes.extend_from_slice(input);
    let start = bytes.as_ptr();
    let capacity = bytes.capacity();
    let owner = bytes.to_bstring();
    assert_eq!(owner.as_ptr(), start);
    let mut bytes = Vec::<u8>::from(owner);
    assert_eq!(bytes.as_ptr(), start);
    assert_eq!(bytes.capacity(), capacity);
    bytes.as_bstring_mut().push(0x7f);
    assert_eq!(bytes.as_bstring().as_ptr(), start);
    bytes.as_bstr_mut().make_ascii_uppercase();
    bytes.as_bstr_mut()[0] = b'z';
    bytes.insert_str(1, b"a\0b");
    let removed: Vec<_> = bytes.drain_bytes(1..4).collect();
    assert_eq!(removed, b"a\0b");
    assert_eq!(bytes.as_ptr(), start);
    println!("mut {:?} {} {} {} {}", bytes, view < "b", "b" < view, expected < b"a", b"a" < expected);
    let pieces: Vec<_> = input.split_str(b"\0").collect();
    println!(
        "search {:?} {:?} {:?} {:?}",
        pieces,
        input.find_non_ascii_byte(),
        input.find_byteset(b"a\xff"),
        input.rfind_not_byteset(b"ab")
    );
}

fn main() {
    let fixed: &[&[u8]] = &[
        b"",
        b"a",
        b"ab",
        b"a\0b\0",
        b"abc",
        b"\0\0",
        b"\"\\\r\n",
        b"\xc0\x80",
        b"\xed\xa0\x80",
        b"\xf0\x90\x80",
        b"\xe2\x82x",
        b"\xef\xbf\xbd",
        "ßø界🙂".as_bytes(),
    ];
    for &s in fixed {
        observe(s);
    }
    for byte in 0..=255u8 {
        observe(&[byte]);
        observe(&[0, 0xe2, byte, 0xa1, b'a', b'\n']);
    }
    let mut region = [b'x'; 192];
    for offset in 0..32 {
        for pos in 0..=128 {
            region[offset + pos] = 0x80;
            let input = &region[offset..offset + 128];
            assert_eq!(input.find_non_ascii_byte(), (pos < 128).then_some(pos));
            assert_eq!(BStr::new(&input[pos..]).as_ptr(), input[pos..].as_ptr());
            region[offset + pos] = b'x';
        }
    }
    println!("alignment ok");
}
