//! Lifetime and offset checks for every range on the unsized type.
//! A returned subrange keeps the storage from the caller. A local
//! subrange leaves the original exclusive borrow usable.
use bstr::{BStr, BString, ByteSlice};

fn tail(bytes: &mut BStr, start: usize) -> &mut BStr {
    &mut bytes[start..]
}

fn prefix(bytes: &mut BStr, end: usize) -> &BStr {
    &bytes[..end]
}

fn whole(bytes: &mut BStr) -> &mut BStr {
    &mut bytes[..]
}

fn named(bytes: &mut BStr) -> &BStr {
    bytes
}

fn raw(bytes: &mut BStr) -> &mut [u8] {
    bytes
}

fn as_bytes(bytes: &mut BStr) -> &[u8] {
    bytes
}

fn interior(bytes: &mut BStr) -> &mut [u8] {
    &mut bytes[1..=3]
}

fn window(input: &BStr) -> &BStr {
    &input[1..input.len() - 1]
}

fn trim(input: &BStr) -> &[u8] {
    &input[..input.len() - 1]
}

fn edit(input: &mut BStr) {
    let length = input.len();
    let left = &mut input[..=2];
    left.reverse();
    let right = &mut input[length - 3..length];
    right.make_ascii_uppercase();
    let edge = &mut input[..2];
    edge[0] ^= 1;
    let part = &input[0..=2];
    let full = &input[..];
    assert_eq!(part.as_ptr(), full.as_ptr());
    assert_eq!(part.len(), 3);
    raw(input)[2] ^= 2;
    let retained = as_bytes(input);
    assert_eq!(retained.len(), length);
    input[1] ^= 3;
}

fn check(data: &[u8]) {
    let shared = BStr::new(data);
    let bounds = window(shared);
    let end = trim(shared);
    assert_eq!(bounds.as_ptr(), data[1..].as_ptr());
    assert_eq!(end.as_ptr(), data.as_ptr());
    assert_eq!(bounds, &data[1..data.len() - 1]);
    assert_eq!(end, &data[..data.len() - 1]);
    let p = &shared[..=2];
    let q = &shared[1..=2];
    assert_eq!(p, &data[..3]);
    assert_eq!(q, &data[1..3]);
    let mut copy = BString::from(shared);
    let address = copy.as_ptr();
    let next = copy[1..].as_ptr();
    let bytes = copy.as_bstr_mut();
    whole(bytes)[0] ^= 0xff;
    let part = interior(bytes);
    assert_eq!(part.as_ptr(), next);
    part.swap(0, 2);
    let first = prefix(bytes, 3);
    assert_eq!(first.as_ptr(), address);
    assert_eq!(first.len(), 3);
    let last = tail(bytes, data.len());
    assert!(last.is_empty());
    edit(bytes);
    let word = named(bytes);
    assert_eq!(word.as_ptr(), address);
    println!("window {p:?} {q:?} {bounds:?} {end:?} {word:?}");
}

fn main() {
    for b in 0..=255u8 {
        check(&[b, 255, 0, b'a', b'z', b, b'x']);
    }
}
