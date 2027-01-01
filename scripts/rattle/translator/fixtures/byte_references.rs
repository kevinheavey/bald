//! Return the referenced storage, including the consuming projection of
//! an exclusive reference. Keep the reference identity and length.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::{Borrow, BorrowMut};
use std::ops::{Deref, DerefMut};

fn borrowed(x: &BStr) -> &BStr {
    Borrow::borrow(x)
}

fn shared(x: &BStr) -> &BStr {
    AsRef::as_ref(x)
}

fn into_slice(x: &mut BStr) -> &mut [u8] {
    x.as_mut()
}

fn into_bytes(x: &mut BStr) -> &mut [u8] {
    BorrowMut::borrow_mut(x)
}

fn bytes(x: &BStr) -> &[u8] {
    <BStr as AsRef<[u8]>>::as_ref(x)
}

fn frozen(x: &mut BStr) -> &[u8] {
    Borrow::borrow(x)
}

fn loan(x: &mut BStr) -> &mut BStr {
    x.borrow_mut()
}

fn freeze(x: &mut BStr) -> &BStr {
    AsRef::as_ref(x)
}

fn deref(x: &BStr) -> &[u8] {
    Deref::deref(x)
}

fn deref_mut(x: &mut BStr) -> &mut [u8] {
    x.deref_mut()
}

fn check(input: &[u8]) {
    let src = input.as_bstr();
    assert_eq!(shared(src).as_ptr(), input.as_ptr());
    assert_eq!(borrowed(src).as_ptr(), input.as_ptr());
    assert_eq!(bytes(src).as_ptr(), input.as_ptr());
    assert_eq!(deref(src).as_ptr(), input.as_ptr());
    let mut buf = BString::from("storage for a different value");
    let previous = buf.as_ptr();
    ToOwned::clone_into(src, &mut buf);
    assert_eq!(buf.as_slice(), input);
    let address = buf.as_ptr();
    // The default computes the owned result before dropping the previous
    // value. Delegating to a Vec clone_from could reuse the allocation.
    assert_ne!(previous, address);
    if !input.is_empty() {
        assert_ne!(address, input.as_ptr());
    }
    let mut other = BString::from("another allocation");
    let copy = <BStr as ToOwned>::clone_into;
    copy(src, &mut other);
    assert_eq!(other.as_slice(), input);
    let dst = buf.as_bstr_mut();
    let a = into_slice(dst);
    assert_eq!(a.as_ptr(), address);
    a.reverse();
    let b = into_bytes(dst);
    assert_eq!(b.as_ptr(), address);
    b.make_ascii_uppercase();
    let c = deref_mut(dst);
    assert_eq!(c.as_ptr(), address);
    if let Some(first) = c.first_mut() {
        *first ^= 49;
    }
    let inside: &mut [u8] = dst.borrow_mut();
    inside.reverse();
    loan(dst).make_ascii_lowercase();
    dst.clone_into(&mut other);
    let d: &[u8] = dst.as_ref();
    assert_eq!(d, other.as_slice());
    let copy = d.to_vec();
    assert_eq!(frozen(dst), copy);
    let value = freeze(dst);
    assert_eq!(value.as_ptr(), address);
    assert_eq!(value.len(), input.len());
    println!("{src:?} {copy:?} {value:?}");
}

fn main() {
    check(b"");
    for b in 0..=255u8 {
        check(&[0, b, 255, b'A', b'z', b]);
    }
}
