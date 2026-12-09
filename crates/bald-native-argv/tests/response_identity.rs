#![cfg(all(kani, unix))]

use std::os::unix::ffi::OsStrExt;

#[kani::proof]
#[kani::unwind(35)]
fn a_native_response_reference_retains_both_filename_identities() {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let byte = kani::any::<u8>() | 0x80;
    let mut word = *b"@\0--bald-internal-native-file=4000";
    let last = word.len() - 1;
    word[last - 1] = HEX[usize::from(byte >> 4)];
    word[last] = HEX[usize::from(byte & 15)];
    // SAFETY: the fixed prefix is ASCII and both replacement bytes came from HEX.
    let word = unsafe { std::str::from_utf8_unchecked(&word) };
    let (lookup, literal) = bald_native_argv::response::native_reference(word).unwrap().unwrap();
    assert_eq!(lookup.as_os_str().as_bytes(), &[byte], "open the byte name following the at-sign");
    let expected = &word[2..];
    assert_eq!(literal.len(), expected.len());
    assert!(std::ptr::eq(literal.as_ptr(), expected.as_ptr()), "fallback is the exact ordinary file token");
    kani::cover!(byte == 0x80);
    kani::cover!(byte == 0xff);
}
