//! Check both orders of every selected comparison family, including the
//! reference combinations Rust supplies via blanket implementations.
use bstr::{BStr, BString, ByteSlice, ByteVec};
use std::borrow::Cow;

fn counted<'a>(array: &'a mut [u8; 4], calls: &mut usize) -> &'a mut [u8; 4] {
    *calls += 1;
    array
}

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
    // The standard library only supplies mixed-mutability equality.
    // In particular, the mutable reference from ByteVec still needs
    // to compare with a string literal without losing its write access.
    macro_rules! equality {
        ($l:expr,$r:expr) => {{
            assert_eq!($l == $r, equal);
            assert_eq!($r == $l, equal);
            assert_eq!($l != $r, !equal);
            assert_eq!($r != $l, !equal);
        }};
    }
    let mut vector = input.to_vec();
    let edit = vector.as_bstring_mut();
    let mut target = bytes.to_vec();
    let unique = target.as_bstr_mut();
    let mut text_copy = text.clone();
    let mut array_copy = array;
    let mut vector_copy = vec.clone();
    let mut slice_copy: &'static [u8] = b"word";
    equality!(edit, "word");
    equality!(edit, bytes);
    equality!(edit, other);
    equality!(&owner, unique);
    // Keep the String loans in source expressions. A user-defined
    // macro could also stringify or match the supplied tokens.
    assert_eq!(&owner == text_copy.as_mut_str(), equal);
    assert_eq!(text_copy.as_mut_str() == &owner, equal);
    assert_eq!(&owner != text_copy.as_mut_str(), !equal);
    assert_eq!(text_copy.as_mut_str() != &owner, !equal);
    equality!(&owner, array_copy.as_mut_slice());
    pair!(edit, unique);
    assert_eq!(edit == text_copy.as_mut_str(), equal);
    assert_eq!(text_copy.as_mut_str() == edit, equal);
    assert_eq!(edit != text_copy.as_mut_str(), !equal);
    assert_eq!(text_copy.as_mut_str() != edit, !equal);
    assert_eq!(edit < text_copy.as_mut_str(), less);
    assert_eq!(text_copy.as_mut_str() < edit, more);
    assert_eq!(edit >= text_copy.as_mut_str(), !less);
    assert_eq!(text_copy.as_mut_str() >= edit, !more);
    pair!(edit, array_copy.as_mut_slice());
    edit.push(b'!');
    assert_eq!(vector.pop(), Some(b'!'));
    let exclusive = vector.as_bstr_mut();
    equality!(exclusive, other);
    equality!(view, unique);
    equality!(exclusive, bytes);
    equality!(exclusive, rhs);
    assert_eq!(exclusive == &array, equal);
    assert_eq!(&array == exclusive, equal);
    assert_eq!(exclusive != &array, !equal);
    assert_eq!(&array != exclusive, !equal);
    equality!(exclusive, &vec);
    equality!(view, &mut slice_copy);
    equality!(view, &mut vector_copy);
    pair!(exclusive, unique);
    pair!(exclusive, array_copy.as_mut_slice());
    assert_eq!(exclusive == text_copy.as_mut_str(), equal);
    assert_eq!(text_copy.as_mut_str() == exclusive, equal);
    assert_eq!(exclusive != text_copy.as_mut_str(), !equal);
    assert_eq!(text_copy.as_mut_str() != exclusive, !equal);
    assert_eq!(exclusive < text_copy.as_mut_str(), less);
    assert_eq!(text_copy.as_mut_str() < exclusive, more);
    assert_eq!(exclusive >= text_copy.as_mut_str(), !less);
    assert_eq!(text_copy.as_mut_str() >= exclusive, !more);
    assert_eq!(text_copy, rhs);
    text_copy.make_ascii_uppercase();
    assert_eq!(text_copy, "WORD");
    assert_eq!(exclusive == &mut array_copy, equal);
    assert_eq!(&mut array_copy == exclusive, equal);
    assert_eq!(exclusive != &mut array_copy, !equal);
    assert_eq!(&mut array_copy != exclusive, !equal);
    assert_eq!(exclusive < &mut array_copy, less);
    assert_eq!(&mut array_copy < exclusive, more);
    assert_eq!(exclusive >= &mut array_copy, !less);
    assert_eq!(&mut array_copy >= exclusive, !more);
    assert_eq!(exclusive <= &mut array_copy, !more);
    assert_eq!(&mut array_copy <= exclusive, !less);
    assert_eq!(exclusive > &mut array_copy, more);
    assert_eq!(&mut array_copy > exclusive, less);
    let mut calls = 0;
    assert_eq!(exclusive < counted(&mut array_copy, &mut calls), less);
    assert_eq!(calls, 1);
    assert_eq!(array_copy, array);
    pair!(exclusive, &mut slice_copy);
    pair!(exclusive, &mut vector_copy);
    exclusive.reverse();
    unique.reverse();
    assert_eq!(vector.iter().rev().copied().collect::<Vec<_>>(), input);
    assert_eq!(target, b"drow");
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
