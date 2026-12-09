#![cfg(all(kani, unix))]
#![feature(ascii_char)]

use bald_native_argv::{HEADER, Parse};
use std::os::unix::ffi::OsStrExt;

// Keep the path length concrete at the OS-string/diagnostic boundary. The
// fixture calls the real filename encoder on the exact bytes it receives.
pub fn encode_name(path: &std::path::Path) -> std::borrow::Cow<'_, str> {
    let [b'-', byte] = *path.as_os_str().as_bytes() else { panic!("wrong diagnostic name") };
    std::borrow::Cow::Owned(bald_input_file_name::encode(&[b'-', byte]).into_owned())
}

// Every name in the fixture is invalid UTF-8 at the second byte.
pub fn invalid_name(bytes: &[u8]) -> Result<&str, std::str::Utf8Error> {
    assert!(matches!(bytes, [b'-', 0x80..=0xff]));
    #[allow(invalid_from_utf8, reason = "the model returns a real validation error for this byte sequence")]
    const ERROR: std::str::Utf8Error = match std::str::from_utf8(b"-\xff") {
        Err(error) => error,
        Ok(_) => panic!("invalid fixture"),
    };
    Err(ERROR)
}

#[kani::proof]
#[kani::stub(bald_input_file_name::of_path, encode_name)]
#[kani::stub(std::str::from_utf8, invalid_name)]
#[kani::unwind(35)]
fn native_dash_word_has_identical_bytes_as_a_diagnostic_or_a_claimed_path() {
    if kani::any() { check::<true>() } else { check::<false>() }
}

fn check<const OWNED: bool>() {
    const HEX: &[std::ascii::Char; 16] = b"0123456789abcdef".as_ascii().unwrap();
    let byte: u8 = kani::any();
    kani::assume(byte >= 0x80);
    let mut token = const { *b"--bald-internal-native-option=2d00".as_ascii().unwrap() };
    let digits = token.last_chunk_mut::<2>().unwrap();
    digits[0] = HEX[usize::from(byte >> 4)];
    digits[1] = HEX[usize::from(byte & 15)];
    let digits_copy = [digits[0] as u8, digits[1] as u8];
    let mut words = vec![HEADER, token.as_str()];
    let mut native = Parse::prepare(&mut words);
    assert!(native.finish().is_err());
    if OWNED {
        let path = native.output(words[0]).unwrap();
        assert_eq!(path.as_os_str().as_bytes(), [b'-', byte]);
    } else {
        let name = native.unclaimed_option(words[0]).unwrap().unwrap();
        assert!(name.as_bytes() == [0, b'2', b'd', digits_copy[0], digits_copy[1]]);
    }
    assert!(native.finish().is_ok());
    kani::cover!(byte == 0x80);
    kani::cover!(byte == 0xff);
}
