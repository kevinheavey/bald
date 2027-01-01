//! Check both orders of every selected comparison family, including the
//! reference combinations Rust supplies via blanket implementations.
use bstr::{BStr, BString};
use std::borrow::Cow;

fn compare(input: &[u8]) {
    let rhs = "word";
    let text = rhs.to_string();
    let bytes = rhs.as_bytes();
    let vec = bytes.to_vec();
    let array = *b"word";
    let other = BStr::new(bytes);
    let view = BStr::new(input);
    let owner = BString::from(view);
    let equal = input == bytes;
    let less = input < bytes;
    let more = input > bytes;
    macro_rules! pair {
        ($l:expr,$r:expr) => {{
            assert_eq!($l == $r, equal);
            assert_eq!($r == $l, equal);
            assert_eq!($l != $r, !equal);
            assert_eq!($r != $l, !equal);
            assert_eq!($l < $r, less);
            assert_eq!($r < $l, more);
            assert_eq!($r >= $l, !more);
            assert_eq!($l >= $r, !less);
        }};
    }
    pair!(owner, vec);
    pair!(&owner, bytes);
    pair!(owner, bytes);
    pair!(owner, text);
    pair!(&owner, rhs);
    pair!(owner, rhs);
    pair!(&owner, other);
    pair!(owner, other);
    pair!(owner, array);
    pair!(owner, &array);

    pair!(view, bytes);
    pair!(view, &bytes);
    pair!(view, rhs);
    pair!(view, &rhs);
    pair!(view, &array);
    pair!(view, &&array);
    pair!(view, &vec);
    pair!(view, vec);
    pair!(view, &text);
    pair!(view, text);
    pair!(view, other);
    assert_eq!(*view == *other, equal);
    assert_eq!(*view < *bytes, less);
    assert_eq!(*view > *rhs, more);
    assert_eq!(*view != *bytes, !equal);
    assert_eq!(owner == *other, equal);
    assert_eq!(*other == owner, equal);
    assert_eq!(*view <= text, !more);
    assert_eq!(vec >= *view, !more);
    assert_eq!(*view == array, equal);
    assert_eq!(view.eq(other), equal);
    assert_eq!(bytes.eq(view), equal);
    assert_eq!(PartialEq::eq(view, other), equal);
    assert_eq!(PartialEq::eq(view, bytes), equal);
    assert_eq!(PartialEq::eq(rhs, view), equal);
    assert_eq!(PartialOrd::partial_cmp(&owner, other), input.partial_cmp(bytes));
    assert_eq!(Ord::cmp(other, view), bytes.cmp(input));
    let b: Cow<'_, BStr> = Cow::Borrowed(other);
    let s: Cow<'_, str> = Cow::Borrowed(rhs);
    let a: Cow<'_, [u8]> = Cow::Borrowed(bytes);
    assert_eq!(view == b, equal);
    assert_eq!(view == s, equal);
    assert_eq!(view == a, equal);
    assert_eq!(b == view, equal);
    assert_eq!(s == view, equal);
    assert_eq!(a == view, equal);
    println!("{input:?} {equal} {less} {more}");
}

fn main() {
    for b in [b"".as_slice(), b"word", b"wor", b"word\0", b"word\xff", b"\0", b"w\xf0\x80\x80", b"Word"] {
        compare(b);
    }
    for b in 0..=255u8 {
        compare(&[b'w', b'o', b'r', b]);
        compare(&[b, b'o', b'r', b'd']);
    }
}
