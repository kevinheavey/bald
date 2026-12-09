#![cfg(all(kani, unix))]

use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

// The fixture has one ASCII option and one invalid UTF-8 word.
pub fn decode_word(word: OsString) -> Result<String, OsString> {
    match word.as_bytes() {
        b"-rpath" => Ok("-rpath".into()),
        [b'@', 0xfe] => Err(OsString::from_vec(vec![b'@', 0xfe])),
        [b'@', 0xff] => Err(OsString::from_vec(vec![b'@', 0xff])),
        _ => panic!("unexpected operand"),
    }
}

// The two-byte raw reference is shorter than every joined output, library and
// runtime-path prefix. Calling the joined ASCII option matcher is a failure.
pub fn unexpected_joined_option(_: &[u8], _: &[u8]) -> bool {
    panic!("joined option comparison on a two-byte response reference")
}

pub fn no_joined_output(bytes: &[u8]) -> Option<usize> {
    assert!(matches!(bytes, [b'@', 0xfe | 0xff]));
    None
}

pub fn encoded_operand(prefix: &str, bytes: &[u8]) -> String {
    let expected = if prefix.len() == "--bald-internal-native-file=".len() {
        "--bald-internal-native-file="
    } else {
        "--bald-internal-native-rpath="
    };
    assert_eq!(prefix.len(), expected.len());
    let i = usize::from(kani::any::<u8>()) % expected.len();
    assert_eq!(prefix.as_bytes()[i], expected.as_bytes()[i]);
    match (prefix.as_bytes().get(23), prefix.len(), bytes) {
        (Some(b'f'), 28, [b'@', 0xfe]) => "--bald-internal-native-file=40fe",
        (Some(b'f'), 28, [b'@', 0xff]) => "--bald-internal-native-file=40ff",
        (Some(b'r'), 29, [b'@', 0xfe]) => "--bald-internal-native-rpath=40fe",
        (Some(b'r'), 29, [b'@', 0xff]) => "--bald-internal-native-rpath=40ff",
        _ => panic!("unexpected path role or bytes"),
    }
    .into()
}

pub fn plain_option(word: &str) -> bool {
    assert!(word == "-rpath");
    false
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

const OPEN: &str = "@\0--bald-internal-native-file=40fe";
const MISSING: &str = "@\0--bald-internal-native-file=40ff";

#[kani::proof]
#[kani::stub(bald_native_argv::needs_escape, plain_option)]
#[kani::stub(bald_native_argv::output_prefix, no_joined_output)]
#[kani::stub(bald_native_argv::encode, encoded_operand)]
#[kani::stub(<[u8]>::eq_ignore_ascii_case, unexpected_joined_option)]
#[kani::stub(std::ffi::OsString::into_string, decode_word)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(12)]
fn native_response_transport_preserves_the_option_and_marks_its_operand_for_expansion() {
    let which: bool = kani::any();
    let operand = if which { vec![b'@', 0xfe] } else { vec![b'@', 0xff] };
    let expected = if which { OPEN } else { MISSING };
    let words = bald_native_argv::response::tokens(vec![OsString::from("-rpath"), OsString::from_vec(operand)])
        .unwrap_or_else(|_| panic!("native response transport rejected a valid operand"));
    assert!(words.len() == 3, "an option cannot consume a response reference during transport");
    let index = usize::from(kani::any::<u8>());
    for (actual, reference) in words.iter().zip([bald_native_argv::HEADER, "-rpath", expected]) {
        assert_eq!(actual.len(), reference.len());
        let at = index % reference.len();
        assert_eq!(actual.as_bytes()[at], reference.as_bytes()[at]);
    }
    kani::cover!(which);
    kani::cover!(!which);
}
