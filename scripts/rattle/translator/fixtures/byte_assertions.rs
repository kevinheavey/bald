//! Direct comparison against a bare str or [u8] can have no BStr
//! operand at all. Standard assertions also hide the comparison behind
//! a temporary borrow of each argument.
use bstr::{BStr, BString, ByteSlice};
use std::assert_eq as same;
use std::cell::Cell;

fn direct(a: &BString, word: &str, bytes: &[u8]) -> bool {
    let input = a.as_slice();
    let equal = input == bytes;
    assert_eq!(*a == *word, equal);
    assert_eq!(*bytes != *a, !equal);
    assert_eq!(*a < *bytes, input < bytes);
    assert_eq!(*word < *a, bytes < input);
    assert_eq!(a.eq(word), equal);
    assert_eq!(a.ne(bytes), !equal);
    assert_eq!(word.eq(a), equal);
    assert_eq!(bytes.eq(a), equal);
    assert_eq!((*word).eq(a), equal);
    assert_eq!(PartialEq::eq(a, bytes), equal);
    assert_eq!(PartialEq::ne(word, a), !equal);
    assert_eq!(PartialOrd::partial_cmp(a, word), input.partial_cmp(bytes));
    assert_eq!(PartialOrd::partial_cmp(bytes, a), bytes.partial_cmp(input));
    equal
}

fn count<'a>(value: &'a str, calls: &Cell<usize>) -> &'a str {
    calls.set(calls.get() + 1);
    value
}

fn check(input: &[u8]) {
    let word = "word";
    let bytes = word.as_bytes();
    let owner = BString::from(input);
    let view = input.as_bstr();
    let equal = direct(&owner, word, bytes);
    let calls = Cell::new(0);
    if equal {
        same!(owner, *count(word, &calls), "should not evaluate {}", count(word, &calls));
        std::assert_eq!(*bytes, owner);
        same!(*view, *word);
    } else {
        assert_ne!(*count(word, &calls), owner, "should not evaluate {}", count(word, &calls));
        std::assert_ne!(owner, *bytes);
        assert_ne!(*word, *view);
    }
    assert_eq!(calls.get(), 1);
    if equal {
        debug_assert_eq!(owner, *count(word, &calls));
        debug_assert!(*view == *word,);
    } else {
        std::debug_assert_ne!(*count(word, &calls), owner);
        std::debug_assert!(*view != *word);
    }
    assert_eq!(calls.get(), if cfg!(debug_assertions) { 2 } else { 1 });
    let mut data = input.to_vec();
    let exclusive = data.as_bstr_mut();
    assert_eq!(*view, *exclusive);
    same!(*exclusive, owner);
    let n = input.len() / 2;
    same!(view[n..], exclusive[n..]);
    assert_eq!(view[..n], input[..n]);
    assert!(input[n..] == exclusive[n..]);
    assert_eq!(view[..] < *word, input < bytes);
    exclusive.reverse();
    data.reverse();
    assert_eq!(data, input);
    assert_eq!(*BStr::new(input), owner);
    println!("{owner:?} {equal}");
}

fn failure(case: u8) {
    let raw = b"\xffx\0";
    let word = "word";
    let value = BString::from(raw);
    let view = raw.as_bstr();
    match case {
        0 => same!(value, *word),
        1 => assert_eq!(*word.as_bytes(), value, "expected {word}"),
        2 => assert_ne!(*view, *raw.as_slice()),
        3 => assert_eq!(*view, *word),
        4 => assert_ne!(*view, value, "original {view:?}"),
        5 => std::assert_ne!(value, *raw.as_slice()),
        6 => assert!(value == *word),
        7 => std::assert!(value == *word, "compared {value:?}"),
        8 => debug_assert!(value == *word),
        9 => std::debug_assert_eq!(*word, value),
        10 => debug_assert_ne!(*view, value, "original {view:?}"),
        _ => unreachable!(),
    }
}

fn main() {
    if let Some(arg) = std::env::args().nth(1) {
        return failure(arg.parse().unwrap());
    }
    check(b"");
    check(b"word");
    for b in 0..=255u8 {
        check(&[b'w', b'o', b'r', b]);
        check(&[b, b'o', b'r', b'd']);
    }
}
