//! Standard-library control for address and allocation observations.
//! Compile the same file directly, without a byte provider or translation.
use std::borrow::Cow;

fn show(label: &str, bytes: &[u8]) {
    let ordinary = bytes.to_vec();
    let boxed = <Box<[u8]> as From<&[u8]>>::from(bytes);
    let p = boxed.as_ptr();
    let exact = boxed.into_vec();
    assert_eq!(exact.as_slice(), bytes);
    assert_eq!(exact.as_ptr(), p);
    assert_eq!(exact.capacity(), bytes.len());
    let mut lazy: Cow<'_, [u8]> = Cow::Borrowed(bytes);
    let borrowed = lazy.clone().into_owned();
    let first = lazy.to_mut();
    let address = first.as_ptr();
    let capacity = first.capacity();
    let cloned = lazy.clone().into_owned();
    let moved = lazy.into_owned();
    assert_eq!(moved.as_ptr(), address);
    assert_eq!(moved.capacity(), capacity);
    for copy in [&ordinary, &exact, &borrowed, &cloned, &moved] {
        assert_eq!(copy.as_slice(), bytes);
        assert!(bytes.is_empty() || copy.as_ptr() != bytes.as_ptr());
    }
    let same = std::ptr::addr_eq(bytes.as_ptr(), p);
    let independent = std::ptr::addr_eq(ordinary.as_ptr(), p);
    println!(
        "{label} {} {same} {independent} {} {} {} {capacity} {}",
        bytes.len(),
        ordinary.capacity(),
        exact.capacity(),
        borrowed.capacity(),
        cloned.capacity()
    );
}

fn main() {
    show("literal", b"");
    show("array", &[]);
    show("vector", &Vec::new());
    show("reserved", &Vec::with_capacity(19));
    show("static-head", &b"bytes"[..0]);
    show("static-tail", &b"bytes"[5..]);
    let data = vec![255u8; 33];
    show("heap-head", &data[..0]);
    show("heap-tail", &data[33..]);
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 32, 33] {
        show("slice", &data[..n]);
    }
}
