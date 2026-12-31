// A child of the original and translated modules so the test can
// compare the private pointer directly, without changing the public API.
use super::{NamePtr, NonNull};

#[inline(never)]
pub fn split(bytes: &[u8]) -> (NamePtr<'_>, u32) {
    NamePtr::new(bytes)
}

fn check_view(bytes: &[u8]) {
    let (p, n) = split(bytes);
    assert_eq!(n as usize, bytes.len());
    assert!(p.start.as_ptr() == bytes.as_ptr().cast_mut());
    assert!(p.start == start_address(bytes));
    #[cfg(native_client)]
    // SAFETY: n came from this split and storage is still borrowed.
    let recovered = unsafe { p.get(n) };
    // The Rattle client is a safe function that calls new and get together.
    // Its proof must supply get's read permission and exact byte count.
    #[cfg(not(native_client))]
    let recovered = super::roundtrip(bytes);
    assert_eq!(recovered, bytes);
    assert_eq!(recovered.as_ptr(), bytes.as_ptr());
}

#[cfg(native_client)]
#[inline(never)]
pub fn start_address(bytes: &[u8]) -> NonNull<u8> {
    NonNull::from(bytes).cast()
}

#[cfg(not(native_client))]
#[inline(never)]
pub fn start_address(bytes: &[u8]) -> NonNull<u8> {
    crate::__rattle_slice_start::address(bytes).cast()
}

pub fn run() {
    // Cover the dangling but aligned start of a vector with no allocation,
    // all unaligned offsets and empty suffixes including one past the end.
    let mut storage = Vec::new();
    check_view(&storage);
    for byte in 0..=65 {
        storage.push(byte);
    }
    let mut cases = 1;
    for start in 0..=storage.len() {
        for end in start..=storage.len() {
            check_view(&storage[start..end]);
            cases += 1;
        }
    }
    assert_eq!(cases, 2279);
}
