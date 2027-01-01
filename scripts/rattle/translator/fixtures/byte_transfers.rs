//! Exercise resolved by-value Cow constructors, consuming matches, and
//! both short and escaping reborrows. The moved owner keeps its buffer.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::{Borrow, BorrowMut, Cow};
use std::collections::{HashMap, HashSet};

fn view(input: &mut BStr) -> &BStr {
    &*input
}

fn copied(input: &BStr) -> BString {
    ToOwned::to_owned(input)
}

fn inner<'a>(input: &&'a BStr) -> &'a BStr {
    input
}

fn bytes_of<'a>(input: &&'a BStr) -> &'a [u8] {
    input
}

fn distinct(input: &mut BStr) {
    let through = &*input;
    let copied = through.to_owned();
    let from_ref: &BStr = through.as_ref();
    assert_eq!(from_ref, copied);
    let target = &mut *input;
    target.make_ascii_lowercase();
    input.make_ascii_uppercase();
}

fn owner(input: BString) -> Cow<'static, BStr> {
    Cow::Owned(input)
}

fn borrowed(input: &BStr) -> Cow<'_, BStr> {
    Cow::Borrowed(input)
}

fn unpack(input: Cow<'_, BStr>) -> BString {
    match input {
        Cow::Borrowed(b) => b.to_owned(),
        Cow::Owned(o) => o,
    }
}

fn check(bytes: &[u8]) {
    let shared = bytes.as_bstr();
    let data = copied(shared);
    let echoed = inner(&shared);
    let plain = bytes_of(&shared);
    assert_eq!(plain.as_ptr(), bytes.as_ptr());
    let mapped = Some(echoed).map(BStr::to_owned).unwrap();
    assert_eq!(mapped, data);
    let mapped = Some(echoed).map(<BStr as ToOwned>::to_owned).unwrap();
    assert_eq!(mapped, data);
    let mut names = HashMap::new();
    names.insert(shared, 1usize);
    assert_eq!(names[shared], 1);
    *names.get_mut(shared).unwrap() += 1;
    assert_eq!(names.remove(shared), Some(2));
    let mut owners = HashMap::new();
    owners.insert(data.clone(), 7);
    assert_eq!(owners[shared], 7);
    let mut boxed: Box<BStr> = bytes.to_vec().into_boxed_slice().into();
    let p = boxed.as_ptr();
    let as_view: &BStr = boxed.as_ref();
    assert_eq!(as_view.as_ptr(), p);
    let through: &BStr = boxed.borrow();
    assert_eq!(through, as_view);
    let as_deref: &BStr = &*boxed;
    assert_eq!(as_deref.as_ptr(), p);
    println!("owned {boxed:?} {:?}", format!("{boxed:>7.3}"));
    let unique: &mut BStr = boxed.as_mut();
    assert_eq!(view(unique), shared);
    let owned: BString = unique.to_owned();
    println!("unique {unique:?} {:?}", format!("{unique:>7.3}"));
    assert_eq!(owned, data);
    unique.make_ascii_lowercase();
    let unique: &mut BStr = boxed.borrow_mut();
    unique.make_ascii_uppercase();
    assert_eq!(unique.as_ptr(), p);
    distinct(&mut *boxed);
    let other: Box<BStr> = bytes.to_vec().into_boxed_slice().into();
    let mut set = HashSet::new();
    set.insert(other);
    assert!(set.contains(shared));
    let cow = borrowed(shared);
    assert_eq!(cow.as_ptr(), bytes.as_ptr());
    let named: &BStr = &*cow;
    assert_eq!(named, shared);
    let inner = unpack(cow);
    let address = inner.as_ptr();
    let cow = owner(inner);
    assert_eq!(cow.as_ptr(), address);
    let out = unpack(cow);
    assert_eq!(out.as_ptr(), address);
    println!("moved {boxed:?} {out:?}");
}

fn main() {
    for s in [b"".as_slice(), b"heLLo", b"\xc3\xa9\0", b"\xff\xed\xa0\x80", b"\xf0\x9f\x8c\xb8"] {
        check(s)
    }
    for b in 0..=255u8 {
        check(&[b, 0, b'A', 0xff, b'a']);
    }
}
