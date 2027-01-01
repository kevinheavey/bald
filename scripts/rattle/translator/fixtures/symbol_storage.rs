//! Check both ends of the transfer from an owned byte string into a
//! symbol and back. The display spelling cannot serve as the exact key.
use bald_symbol_pattern::{
    Pattern,
    text::{Name, Text},
};
use bstr::{BStr, BString};

fn check(bytes: &[u8]) {
    let owner = BString::from(bytes);
    let original: &BStr = owner.as_ref();
    let debug = format!("{original:?}");
    let start = original.as_ptr();
    let input: Vec<u8> = owner.into();
    assert_eq!(input.as_ptr(), start);
    assert_eq!(input.len(), input.capacity());
    let text = Text::from(input);
    assert_eq!(text.as_ptr(), start);
    assert_eq!(format!("{text:?}"), debug);
    let copy = text.clone();
    assert_eq!(copy, text);
    if !bytes.is_empty() {
        assert_ne!(copy.as_ptr(), start);
    }
    let exact = Pattern::exact_bytes(copy.as_slice());
    drop(copy);
    assert_eq!(exact.exact_name(), Some(bytes));
    let display = exact.text();
    assert_eq!(exact.matches(display.as_bytes()), std::str::from_utf8(bytes).is_ok());
    let ascii = bytes.is_ascii();
    let kept = if ascii {
        let name = Name::from_ascii(text).unwrap();
        assert_eq!(name.as_bytes().as_ptr(), start);
        assert_eq!(name.as_str().as_bytes(), bytes);
        Pattern::Exact(name).into_exact().unwrap()
    } else {
        assert!(Name::from_ascii(text.clone()).is_none());
        text.into_vec()
    };
    assert_eq!(kept.as_ptr(), start);
    let result = BString::from(kept);
    let view: &BStr = result.as_ref();
    assert_eq!(view.as_ptr(), start);
    assert!(exact.matches(view));
    println!("{debug} {ascii} {:?} {display:?}", exact.expression_bytes());
}

fn main() {
    let cases: &[&[u8]] = &[
        b"",
        b"foo",
        b"_Z3foo$0.2",
        b"x\0?*",
        b"line\nquote\"\\",
        b"[\x7f-]",
        b"\xff",
        b"\xfe",
        b"\xef\xbf\xbd",
        b"\xc0\x80",
        b"\xe2\x82",
        b"\xed\xa0\x80",
        b"a\x80b",
        b"\xf0\x9f\x98\x80",
        b"\xf0\x9f\x98\x80\xff",
    ];
    for &bytes in cases {
        check(bytes);
    }
}
