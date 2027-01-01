//! Both Box and Cow can be cloned as owners or explicitly dereferenced
//! to select ToOwned on the underlying unsized byte string.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::Cow;
use std::cell::Cell;

fn copy_box(value: &Box<BStr>) -> Box<BStr> {
    value.to_owned()
}

fn counted<'a>(input: &'a BStr, calls: &Cell<usize>) -> &'a BStr {
    calls.set(calls.get() + 1);
    input
}

fn suffix<'a>(input: &'a Cow<'_, BStr>, start: usize) -> &'a BStr {
    &input[start..]
}

fn exercise(input: &[u8]) {
    let view = input.as_bstr();
    let mut data = input.to_vec();
    let unique = data.as_bstr_mut();
    let boxed: Box<BStr> = input.to_vec().into_boxed_slice().into();
    let owned_address = boxed.as_ptr();
    let direct: Box<BStr> = boxed.to_owned();
    let from_target: BString = (*boxed).to_owned();
    let from_borrow = copy_box(&boxed);
    let from_shared: BString = (*view).to_owned();
    let from_unique: BString = (*unique).to_owned();
    let cow: Cow<'_, BStr> = Cow::Borrowed(view);
    let from_cow: BString = (*cow).to_owned();
    let cloned: Cow<'_, BStr> = cow.to_owned();
    assert!(matches!(cloned, Cow::Borrowed(_)));
    assert_eq!(cloned.as_ptr(), input.as_ptr());
    let calls = Cell::new(0);
    let from_call: BString = (*counted(view, &calls)).to_owned();
    let nested: BString = (*Cow::Borrowed(counted(view, &calls))).to_owned();
    assert_eq!(calls.get(), 2);
    for copy in [direct, from_borrow] {
        assert_eq!(&*copy, input);
        if !input.is_empty() {
            assert_ne!(copy.as_ptr(), owned_address);
        }
    }
    for copy in [from_target, from_shared, from_unique, from_cow, from_call, nested] {
        assert_eq!(copy.as_slice(), input);
        if !input.is_empty() {
            assert_ne!(copy.as_ptr(), input.as_ptr());
            assert_ne!(copy.as_ptr(), owned_address);
            assert_ne!(copy.as_ptr(), unique.as_ptr());
        }
    }
    let start = input.len() / 2;
    let end = input.len();
    let a: BString = view[start..].to_owned();
    let b: BString = unique[start..end].to_owned();
    let c: BString = boxed[start..].to_owned();
    let d: BString = cow[start..].to_owned();
    for copy in [a, b, c, d] {
        assert_eq!(copy.as_slice(), &input[start..]);
    }
    let owner: Cow<'_, BStr> = Cow::Owned(BString::from(input));
    let owner_ptr = owner.as_ptr();
    assert_eq!(suffix(&cow, start).as_ptr(), input[start..].as_ptr());
    let tail = suffix(&owner, start);
    assert_eq!(tail, &input[start..]);
    assert_eq!(tail.as_ptr(), owner[start..].as_ptr());
    let recovered = owner.into_owned();
    assert_eq!(recovered.as_ptr(), owner_ptr);
    let mut dst = BString::from(Vec::with_capacity(2048));
    let before = dst.as_ptr();
    (*boxed).clone_into(&mut dst);
    assert_ne!(dst.as_ptr(), before);
    assert_eq!(dst.as_slice(), input);
    let before = dst.as_ptr();
    (*cow).clone_into(&mut dst);
    if !input.is_empty() {
        assert_ne!(dst.as_ptr(), before);
    }
    assert_eq!(dst.as_slice(), input);
    let mut reserved = BString::from(Vec::with_capacity(4096));
    unique[start..].clone_into(&mut reserved);
    assert_eq!(reserved.as_slice(), &input[start..]);
    assert!(reserved.capacity() < 4096);
    assert_eq!(owned_address, boxed.as_ptr());
    println!("{} {} {dst:?}", input.len(), dst.capacity());
}

fn main() {
    for input in [b"".as_slice(), b"\xff\0", b"raw-name", b"\xf0\x90\x80\x80"] {
        exercise(input);
    }
    for x in 0..=255u8 {
        exercise(&[x, 0, x ^ 0xff]);
    }
}
