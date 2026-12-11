#![cfg(kani)]

use bald_response_bytes::{Content, read};

// For a UTF-8 BOM followed by the same non-BOM-leading payload, validation
// may choose the text or the native path. Adding the BOM must not add bytes
// to the first argument in either representation.
#[kani::proof]
#[kani::unwind(8)]
fn utf8_bom_is_transport_metadata_for_both_backends() {
    let byte: u8 = kani::any();
    let plain = read(vec![b'x', byte], false, false).unwrap();
    let marked = read(vec![0xef, 0xbb, 0xbf, b'x', byte], false, false).unwrap();
    match (plain, marked) {
        (Content::Text(a, ta), Content::Text(b, tb)) => {
            assert!(a == b && ta == tb);
        }
        (Content::Native(a), Content::Native(b)) => assert_eq!(a, b),
        _ => unreachable!("a BOM must preserve the choice of backend"),
    }
}
