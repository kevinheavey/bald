#![cfg(all(kani, unix))]

use std::ffi::OsString;
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

pub mod response {
    include!("../src/lib.rs");

    // The readable fixture has exactly zero bytes and therefore yields no words.
    #[allow(dead_code, reason = "Kani calls this tokenizer stub")]
    fn empty_words(args: &mut Arguments, buffer: usize) -> Result<Vec<Span>> {
        assert!(args.buffers[buffer].is_empty());
        Ok(Vec::new())
    }

    #[allow(dead_code, reason = "Kani checks the fixture never enters Windows quoting")]
    fn windows(_: &mut Arguments, _: usize) -> Result<Vec<Span>> {
        panic!("Windows quoting selected for a POSIX response")
    }

    #[allow(dead_code, reason = "Kani checks that the empty response is text")]
    fn nonempty_native(_: &mut Arguments, _: &[u8], _: usize) -> Result<()> {
        panic!("the empty response has no invalid UTF-8")
    }

    #[allow(dead_code, reason = "Kani checks that the explicit POSIX mode is preserved")]
    fn discover(_: &Arguments, _: &[Span], _: bool, _: bool) -> ResponseOptions {
        panic!("unexpected driver discovery")
    }

    pub(super) fn expanded(word: &str) -> Arguments {
        let mut args = Arguments { native_argv: true, quoting: Quoting::Posix, ..Default::default() };
        let spans = args.push_joined(&[word]);
        assert!(args.expand_response(spans[0], 0).is_ok());
        args
    }
}

// Both fixtures use a one-byte response filename. The first file expands to
// an empty word list. The second cannot be opened and must remain a literal.
pub fn read_fixture(path: impl AsRef<Path>) -> io::Result<Vec<u8>> {
    match path.as_ref().as_os_str().as_bytes() {
        [0xfe] => Ok(Vec::new()),
        [0xff] => Err(io::ErrorKind::NotFound.into()),
        _ => panic!("unexpected response filename"),
    }
}

// The fixture has one ASCII option and one invalid UTF-8 word.
pub fn decode_word(word: OsString) -> Result<String, OsString> {
    match word.as_bytes() {
        b"-rpath" => Ok("-rpath".into()),
        [b'@', 0xfe] => Err(OsString::from_vec(vec![b'@', 0xfe])),
        [b'@', 0xff] => Err(OsString::from_vec(vec![b'@', 0xff])),
        _ => panic!("unexpected operand"),
    }
}

// The production NUL scan uses libc memchr.
pub fn nul_len(bytes: &[u8]) -> usize {
    bytes.iter().position(|&byte| byte == 0).unwrap_or(bytes.len())
}

// These unquoted fixture words contain no escapes. Check every byte as it
// crosses the POSIX word tokenizer boundary and return its actual length.
pub fn word<const GNU: bool>(bytes: &[u8], out: &mut Vec<u8>) -> usize {
    assert!(!GNU);
    match bytes {
        [b'-', b'r', b'p', b'a', b't', b'h', b' ', b'@', 0xfe | 0xff] => {
            out.extend_from_slice(b"-rpath");
            6
        }
        [b'@', 0xfe] => {
            out.extend_from_slice(&[b'@', 0xfe]);
            2
        }
        [b'@', 0xff] => {
            out.extend_from_slice(&[b'@', 0xff]);
            2
        }
        _ => panic!("unexpected POSIX word"),
    }
}

pub fn plain_option(word: &str) -> bool {
    assert!(word == "-rpath");
    false
}

pub fn empty_contents(bytes: Vec<u8>, _: bool, _: bool) -> anyhow::Result<bald_response_bytes::Content> {
    assert!(bytes.is_empty());
    Ok(bald_response_bytes::Content::Text(String::new(), false))
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

const OPEN: &str = "@\0--bald-internal-native-file=40fe";
const MISSING: &str = "@\0--bald-internal-native-file=40ff";

#[kani::proof]
#[kani::stub(bald_response_bytes::nul_len, nul_len)]
#[kani::stub(bald_response_bytes::quoting::posix_word, word)]
#[kani::stub(bald_native_argv::needs_escape, plain_option)]
#[kani::stub(std::ffi::OsString::into_string, decode_word)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(12)]
fn native_response_transport_preserves_the_option_and_marks_its_operand_for_expansion() {
    if kani::any() {
        check_transport(b"-rpath @\xfe", OPEN);
    } else {
        check_transport(b"-rpath @\xff", MISSING);
    }
}

fn check_transport(source: &[u8], expected: &str) {
    let words = bald_response_bytes::tokens(source, false, false).unwrap();
    assert!(words.len() == 3, "an option cannot consume a response reference during transport");
    assert!(words[0] == bald_native_argv::HEADER);
    assert!(words[1] == "-rpath");
    assert!(words[2] == expected);
    kani::cover!(true);
}

#[kani::proof]
#[kani::stub(std::fs::read, read_fixture)]
#[kani::stub(bald_response_bytes::read, empty_contents)]
#[kani::stub(response::Arguments::tokenize_response, response::empty_words)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(8)]
fn native_response_expansion_opens_the_byte_name_or_keeps_the_entire_literal() {
    let readable: bool = kani::any();
    let expanded = response::expanded(if readable { OPEN } else { MISSING });
    let mut words = expanded.iter();
    if !readable {
        assert!(words.next() == Some("--bald-internal-native-file=40ff"), "retain the literal at-sign and byte FF");
    }
    assert!(words.next().is_none(), "a readable empty response contributes no words");
    kani::cover!(readable);
    kani::cover!(!readable);
}
