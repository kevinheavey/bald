#![cfg(all(kani, unix))]

use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

pub mod response {
    // The production reader branches only on success or failure. Model that
    // boundary without bringing the standard library's boxed error destructor
    // into CBMC. Both uses of fs::read in the included module typecheck against
    // this model; any new use of an error payload must revisit the contract.
    mod std {
        pub(super) use ::std::{env, ffi, mem, path, str};
        #[cfg(test)]
        pub(super) use ::std::{process, sync, time};
        pub(super) mod fs {
            #[cfg(test)]
            pub(in super::super) use ::std::fs::{remove_file, write};

            pub(in super::super) fn read(path: impl AsRef<::std::path::Path>) -> Result<Vec<u8>, ()> {
                super::super::super::read_fixture(path)
            }
        }
    }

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

    #[allow(dead_code, reason = "the fixture's only readable response contains zero tokens")]
    fn expand_empty(_: &mut Arguments, spans: Vec<Span>, depth: usize) -> Result<()> {
        assert!(spans.is_empty() && depth == 1);
        Ok(())
    }

    pub(super) fn expanded(word: &str) -> std::mem::ManuallyDrop<Arguments> {
        let mut args = Arguments { native_argv: true, quoting: Quoting::Posix, ..Default::default() };
        args.buffers.push(word.into());
        args.expand_response(Span::buffer(0, 0, word.len()), 0).unwrap_or_else(|error| {
            std::mem::forget(error);
            panic!("unexpected expansion failure");
        });
        std::mem::ManuallyDrop::new(args)
    }
}

// Both fixtures use a one-byte response filename. The first file expands to
// an empty word list. The second cannot be opened and must remain a literal.
pub fn read_fixture(path: impl AsRef<Path>) -> Result<Vec<u8>, ()> {
    match path.as_ref().as_os_str().as_bytes() {
        [0xfe] => Ok(Vec::new()),
        [0xff] => Err(()),
        _ => panic!("unexpected response filename"),
    }
}

// The byte-identity harness checks the production lookup independently for all
// one-byte non-UTF-8 filenames. Here the filesystem model has two entries.
pub fn lookup(word: &str) -> Result<Option<(std::path::PathBuf, &str)>, String> {
    assert_eq!(word.len(), OPEN.len());
    let raw = match word.as_bytes().last() {
        Some(b'e') => 0xfe,
        Some(b'f') => 0xff,
        _ => panic!("unexpected response token"),
    };
    let expected = if raw == 0xfe { OPEN } else { MISSING };
    let i = usize::from(kani::any::<u8>()) % expected.len();
    assert_eq!(word.as_bytes()[i], expected.as_bytes()[i]);
    Ok(Some((OsString::from_vec(vec![raw]).into(), &word[2..])))
}

pub fn empty_contents(bytes: Vec<u8>, _: bool, _: bool) -> anyhow::Result<bald_response_bytes::Content> {
    assert!(bytes.is_empty());
    Ok(bald_response_bytes::Content::Text(String::new(), false))
}

pub fn unexpected_error_drop(_: &mut anyhow::Error) {
    panic!("successful response expansion constructed and discarded a diagnostic")
}

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

const OPEN: &str = "@\0--bald-internal-native-file=40fe";
const MISSING: &str = "@\0--bald-internal-native-file=40ff";

#[kani::proof]
#[kani::stub(bald_native_argv::response::native_reference, lookup)]
#[kani::stub(response::Arguments::expand_all, response::expand_empty)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(bald_response_bytes::read, empty_contents)]
#[kani::stub(response::Arguments::tokenize_response, response::empty_words)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(2)]
fn native_response_expansion_opens_the_readable_file_or_retains_the_missing_filename() {
    let readable: bool = kani::any();
    let expanded = response::expanded(if readable { OPEN } else { MISSING });
    let mut words = expanded.iter();
    if !readable {
        let literal = words.next().unwrap();
        let expected = "--bald-internal-native-file=40ff";
        assert_eq!(literal.len(), expected.len());
        let i = usize::from(kani::any::<u8>()) % expected.len();
        assert_eq!(literal.as_bytes()[i], expected.as_bytes()[i]);
    }
    assert!(words.next().is_none());
    kani::cover!(readable);
    kani::cover!(!readable);
}
