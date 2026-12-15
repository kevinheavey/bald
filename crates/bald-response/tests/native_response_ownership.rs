#![cfg(all(kani, unix))]
#![recursion_limit = "512"]
#![feature(allocator_api, vec_push_within_capacity)]

use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

pub mod response {
    // The production reader can distinguish directory errors from missing files. Model that
    // boundary without bringing the standard library's boxed error destructor
    // into CBMC. Both uses of fs::read in the included module typecheck against
    // this model; any new use of an error payload must revisit the contract.
    mod std {
        pub(super) use ::std::{env, ffi, io, iter, mem, path, str};
        #[cfg(test)]
        pub(super) use ::std::{process, sync, time};
        pub(super) mod fs {
            #[cfg(test)]
            pub(in super::super) use ::std::fs::{remove_file, write};

            pub(in super::super) fn read(
                path: impl AsRef<::std::path::Path>,
            ) -> Result<Vec<u8>, super::super::super::ReadError> {
                super::super::super::read_fixture(path)
            }
        }
    }

    // Exact scalar strcspn for the two NUL-terminated strings supplied by
    // the tokenizer. CBMC cannot execute the external libc implementation.
    mod libc {
        pub(super) unsafe fn strcspn(data: *const u8, reject: *const u8) -> usize {
            let mut n = 0;
            // SAFETY: strcspn takes two valid NUL-terminated strings.
            // Check that the reject syntax hasn't changed before scanning.
            unsafe {
                assert!(*reject == b'"' && *reject.add(1) == b'\'');
                assert!(*reject.add(2) == b'\\' && *reject.add(3) == 11 && *reject.add(4) == 0);
                let stop = |byte| matches!(byte, 0 | b'"' | b'\'' | b'\\' | 11);
                while !stop(*data.add(n)) {
                    n += 1;
                    if stop(*data.add(n)) {
                        break;
                    }
                    n += 1;
                }
            }
            n
        }
    }

    include!("../src/lib.rs");

    // Observe the caller's handoff, before the file reader runs. Return
    // its spans unchanged and leave one marker for the caller check.
    #[allow(dead_code, reason = "Kani checks the CLI handoff")]
    fn handoff(args: &mut Arguments, spans: Vec<Span>, depth: usize) -> Result<()> {
        assert!(depth == 0);
        assert!(matches!(args.quoting, Quoting::Undecided));
        assert!(!args.gnu_response && !args.native_argv && !args.pe_frontend && args.isolated.is_none());
        assert!(args.program() == Some(std::ffi::OsStr::new("ld.lld")));
        assert!(args.decoded.is_empty() && args.expanded.is_empty());
        assert!(args.buffers.len() == 1 && spans.len() == 3);
        let check = |span: Span, start: usize, end: usize| {
            assert!(matches!(span.source, Source::Buffer(0)) && span.start == start && span.end == end);
        };
        check(spans[0], 0, 1);
        check(spans[1], 1, 3);
        check(spans[2], 3, 4);
        args.expanded = spans;
        args.decoded.push(1);
        Ok(())
    }

    #[allow(dead_code, reason = "Kani checks the canonical driver avoids LINK defaults")]
    fn unexpected_defaults(_: &mut Arguments, _: &mut Vec<Span>, _: [Option<std::ffi::OsString>; 2]) -> Result<()> {
        panic!("unexpected link defaults")
    }

    // Both halves start with the same storage, program and packed spans.
    // No startup switches or link defaults accompany this ELF command.
    fn invocation(case: usize) -> (Arguments, Vec<Span>) {
        let mut args = Arguments {
            program: Some(Program::Environment("ld.lld".into())),
            buffers: Vec::with_capacity(3),
            expanded: Vec::with_capacity(6),
            decoded: Vec::with_capacity(2),
            ..Default::default()
        };
        args.buffers.push(["a@0z", "a@1z", "a@2z", "a@3z", "a@4z"][case].to_owned());
        let spans = vec![Span::buffer(0, 0, 1), Span::buffer(0, 1, 3), Span::buffer(0, 3, 4)];
        (args, spans)
    }

    pub(super) fn dispatch(case: usize) {
        let (mut args, spans) = invocation(case);
        let Ok(()) = args.expand_cli(spans) else { panic!("CLI dispatch failed") };
        assert!(args.decoded.as_slice() == [1]);
        let args = std::mem::ManuallyDrop::new(args);
        let mut sent = args.iter();
        assert!(sent.next() == Some("a") && sent.next() == Some(super::REFERENCES[case]) && sent.next() == Some("z"));
        assert!(sent.next().is_none());
    }

    // Compare the whole buffer. The two short chunks keep memcmp
    // within the same bound as the token loops.
    fn same_bytes(actual: &[u8], expected: &[u8]) {
        assert!(actual.len() == expected.len());
        let prefix = expected.len().min(3);
        assert!(actual[..prefix] == expected[..prefix]);
        assert!(actual[prefix..] == expected[prefix..]);
    }

    fn same_span(actual: Span, expected: Span) {
        assert!(actual.start == expected.start && actual.end == expected.end);
        match (actual.source, expected.source) {
            (Source::Buffer(left), Source::Buffer(right)) => {
                assert!(left == right);
            }
            (Source::Decoded, Source::Decoded) => (),
            _ => panic!("token storage differs"),
        }
    }

    fn same_spans(actual: &[Span], expected: &[Span]) {
        assert!(actual.len() == expected.len());
        if let Some(&first) = expected.first() {
            same_span(actual[0], first);
        }
        if expected.len() > 1 {
            assert!(expected.len() == 2);
            same_span(actual[1], expected[1]);
        }
    }

    include!("kani/frame.rs");
    #[allow(dead_code, reason = "Kani substitutes the response pass and startup boundaries")]
    mod discovery {
        include!("kani/discovery.rs");
    }
    pub(super) mod order {
        include!("kani/order.rs");
    }

    fn before_frame(case: usize, depth: usize) -> (Arguments, Span) {
        let (mut args, spans) = invocation(case);
        args.quoting = Quoting::Undecided;
        args.expanded.push(spans[0]);
        let mut argument = spans[1];
        if depth == 1 {
            let Ok(Some((child, 1))) = frame(&mut args, argument, 0) else { panic!("outer file required") };
            argument = child[0];
        }
        (args, argument)
    }

    pub(super) fn check_frame(case: usize, depth: usize) {
        let (mut actual, argument) = before_frame(case, depth);
        let (mut expected, marker) = before_frame(case, depth);
        let Ok(result) = actual.expand_response(argument, depth) else { panic!("response failed") };
        let Ok(reference) = frame(&mut expected, marker, depth) else { panic!("invalid fixture") };
        assert!(actual.quoting == expected.quoting);
        same_bytes(actual.program().unwrap().as_encoded_bytes(), b"ld.lld");
        assert!(actual.isolated.is_none());
        assert!(!actual.gnu_response && !actual.native_argv && !actual.pe_frontend);
        assert!(actual.buffers.len() == expected.buffers.len());
        for (i, text) in expected.buffers.iter().enumerate() {
            same_bytes(actual.buffers[i].as_bytes(), text.as_bytes());
        }
        assert!(actual.decoded == expected.decoded);
        same_spans(&actual.expanded, &expected.expanded);
        match (&result, &reference) {
            (Some((tokens, level)), Some((spans, target))) => {
                assert!(*level == *target);
                same_spans(tokens, spans);
            }
            (None, None) => (),
            _ => panic!("expected nested response or retained literal"),
        }
        std::mem::forget((actual, expected, result, reference));
    }

    // Exact handoff for the four outer and three readable child states.
    // The frame checks its call against this table. The tokenizer checks
    // independently that it realizes every listed state transition.
    struct Tokens {
        file: &'static str,
        stored: &'static str,
        incoming: &'static [u8],
        decoded: &'static [u8],
        words: Option<[Span; 2]>,
    }
    const COMMANDS: [&str; 4] = ["a@0z", "a@1z", "a@2z", "a@3z"];
    const OUTER_TEXT: [&str; 4] = ["@n r\0", "@e r\0", "\\@m r\0", "\\@n r\0"];
    fn token_row(case: usize, buffer: usize) -> Tokens {
        let b = |lo, hi| Span::buffer(buffer, lo, hi);
        match (buffer, case) {
            (1, 0 | 1) => Tokens {
                file: if case == 0 { "@n r" } else { "@e r" },
                stored: OUTER_TEXT[case],
                incoming: b"",
                decoded: b"",
                words: Some([b(0, 2), b(3, 4)]),
            },
            (1, 2 | 3) => Tokens {
                file: if case == 2 { "\\@m r" } else { "\\@n r" },
                stored: OUTER_TEXT[case],
                incoming: b"",
                decoded: if case == 2 { b"@m" } else { b"@n" },
                words: Some([Span::decoded(0, 2), b(4, 5)]),
            },
            (2, 0 | 3) => {
                let retained: &[u8] = if case == 3 { b"@n" } else { b"" };
                Tokens {
                    file: "x y",
                    stored: "x y\0",
                    incoming: retained,
                    decoded: retained,
                    words: Some([b(0, 1), b(2, 3)]),
                }
            }
            (2, 1) => Tokens { file: "", stored: "\0", incoming: b"", decoded: b"", words: None },
            _ => panic!("unreachable tokenizer call"),
        }
    }

    // Six bytes suffice including the appended NUL. Scalar checks avoid
    // giving all the nested loops a memcmp-sized unwind bound.
    fn token_bytes(actual: &[u8], expected: &[u8]) {
        assert!(actual.len() == expected.len() && expected.len() <= 6);
        let at = |i| {
            if i < expected.len() {
                assert!(actual[i] == expected[i]);
            }
        };
        at(0);
        at(1);
        at(2);
        at(3);
        at(4);
        at(5);
    }

    fn token_base(args: &Arguments, case: usize, buffer: usize) {
        assert!(args.quoting == Quoting::Posix && !args.gnu_response && !args.native_argv);
        assert!(!args.pe_frontend && args.isolated.is_none());
        assert!(args.buffers.len() == buffer + 1);
        assert!(args.expanded.len() == 1);
        same_span(args.expanded[0], Span::buffer(0, 0, 1));
        token_bytes(args.program().unwrap().as_encoded_bytes(), b"ld.lld");
        token_bytes(args.buffers[0].as_bytes(), COMMANDS[case].as_bytes());
        if buffer == 2 {
            token_bytes(args.buffers[1].as_bytes(), OUTER_TEXT[case].as_bytes());
        }
    }

    fn token_input(args: &Arguments, case: usize, buffer: usize, row: &Tokens) {
        token_base(args, case, buffer);
        token_bytes(args.buffers[buffer].as_bytes(), row.file.as_bytes());
        token_bytes(&args.decoded, row.incoming);
        assert!(args.buffers[buffer].capacity() == 8 && args.decoded.capacity() == 2);
    }

    fn token_result(args: &Arguments, case: usize, buffer: usize, row: &Tokens, words: &[Span]) {
        token_base(args, case, buffer);
        token_bytes(args.buffers[buffer].as_bytes(), row.stored.as_bytes());
        token_bytes(&args.decoded, row.decoded);
        same_spans(words, row.words.as_ref().map_or(&[][..], |pair| &pair[..]));
    }

    // Used only at the two proven expansion call sites. No file choice,
    // parsing of the @ marker, quoting decision or depth result is modeled.
    #[allow(dead_code, reason = "named by kani::stub")]
    fn token_contract(args: &mut Arguments, buffer: usize) -> Result<Vec<Span>> {
        let case = usize::from(args.buffers[0].as_bytes()[2] - b'0');
        let row = token_row(case, buffer);
        token_input(args, case, buffer, &row);
        args.buffers[buffer].push('\0');
        if row.decoded.len() > row.incoming.len() {
            args.decoded.push(row.decoded[0]);
            args.decoded.push(row.decoded[1]);
        }
        let mut words = Vec::with_capacity(8);
        if let Some([first, last]) = row.words {
            words.push(first);
            words.push(last);
        }
        token_result(args, case, buffer, &row, &words);
        Ok(words)
    }

    pub(super) fn actual_tokens(case: usize, buffer: usize) -> usize {
        let row = token_row(case, buffer);
        let (mut args, spans) = invocation(case);
        args.quoting = Quoting::Posix;
        args.expanded.push(spans[0]);
        if buffer == 2 {
            args.buffers.push(OUTER_TEXT[case].to_owned());
            if case == 3 {
                args.decoded.push(b'@');
                args.decoded.push(b'n');
            }
        }
        let mut file = String::with_capacity(8);
        file.push_str(row.file);
        args.buffers.push(file);
        token_input(&args, case, buffer, &row);
        let Ok(words) = args.tokenize_response(buffer) else { panic!("tokenizer error") };
        token_result(&args, case, buffer, &row, &words);
        let count = words.len();
        std::mem::forget((args, spans, words));
        count
    }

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

    #[allow(dead_code, reason = "Kani checks that these response files are text")]
    fn nonempty_native(_: &mut Arguments, _: &[u8], _: usize) -> Result<(Vec<Span>, usize)> {
        panic!("fixture responses are ASCII")
    }

    #[allow(dead_code, reason = "Kani checks that the explicit POSIX mode is preserved")]
    fn discover(_: &Arguments, _: &[Span], _: bool, _: bool) -> ResponseOptions {
        panic!("unexpected driver discovery")
    }

    pub(super) fn expanded(word: &str) -> std::mem::ManuallyDrop<Arguments> {
        let mut args = Arguments { native_argv: true, quoting: Quoting::Posix, ..Default::default() };
        args.buffers.push(word.into());
        let child = args.expand_response(Span::buffer(0, 0, word.len()), 0).unwrap_or_else(|error| {
            std::mem::forget(error);
            panic!("unexpected expansion failure");
        });
        if let Some((spans, depth)) = child {
            assert!(spans.is_empty() && depth == 1);
        }
        std::mem::ManuallyDrop::new(args)
    }
}

pub struct ReadError;
impl ReadError {
    fn kind(&self) -> std::io::ErrorKind {
        std::io::ErrorKind::NotFound
    }
}

// The native fixtures use a one-byte response filename. The first file expands to
// an empty word list. The second cannot be opened and must remain a literal.
pub fn read_fixture(path: impl AsRef<Path>) -> Result<Vec<u8>, ReadError> {
    let content: &[u8] = match path.as_ref().as_os_str().as_bytes() {
        [0xfe] | b"e" => b"",
        [0xff] | b"m" | b"4" => return Err(ReadError),
        b"0" => b"@n r",
        b"1" => b"@e r",
        b"2" => br"\@m r",
        b"3" => br"\@n r",
        b"n" => b"x y",
        _ => panic!("unexpected response filename"),
    };
    // Leave room for the tokenizer's NUL terminator.
    let mut bytes = Vec::with_capacity(8);
    bytes.extend_from_slice(content);
    Ok(bytes)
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
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(bald_response_bytes::read, empty_contents)]
#[kani::stub(response::Arguments::tokenize_response, response::empty_words)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(2)]
fn native_response_expansion_opens_the_readable_file_or_retains_the_missing_filename() {
    let readable: bool = kani::any();
    let expanded = response::expanded(if readable { OPEN } else { MISSING });
    assert!(expanded.iter().len() == usize::from(!readable));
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

const REFERENCES: [&str; 5] = ["@0", "@1", "@2", "@3", "@4"];

// A canonical ELF driver with these three tokens must finish the fast
// startup scan without any fallback name inference or environment reads.
pub fn fallback_name(_: Option<&std::ffi::OsStr>) -> Option<&str> {
    panic!("unexpected noncanonical name")
}
pub fn fallback_driver(_: Option<&std::ffi::OsStr>) -> bald_driver_options::ProgramDriver {
    panic!("unexpected driver inference")
}
pub fn unexpected_environment(_: bald_env::Var) -> Option<OsString> {
    panic!("unexpected environment read")
}

pub fn unexpected_match(_: bald_driver_options::Driver, _: &str) -> Option<bald_driver_options::Matched> {
    panic!("unexpected link defaults scan")
}
pub fn unexpected_operand(_: bald_driver_options::Driver, _: &str, _: Option<&str>) -> usize {
    panic!("unexpected option scan")
}

#[kani::proof]
#[kani::stub(bald_driver_options::matched, unexpected_match)]
#[kani::stub(bald_driver_options::scan::operand_count, unexpected_operand)]
#[kani::stub(response::Arguments::expand_all, response::handoff)]
#[kani::stub(response::Arguments::add_link_environment, response::unexpected_defaults)]
#[kani::stub(bald_args_spelling::program::name, fallback_name)]
#[kani::stub(bald_driver_options::ProgramDriver::for_program, fallback_driver)]
#[kani::stub(bald_env::get, unexpected_environment)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(7)]
fn cli_dispatch_supplies_the_initial_expansion_state() {
    let case = kani::any_where(|i: &usize| *i < REFERENCES.len());
    response::dispatch(case);
    kani::cover!(case == 0, "ordinary nested reference");
    kani::cover!(case == 4, "missing outer reference");
}

// Same NUL position as memchr, including embedded or absent NULs.
pub fn nul_length(text: &[u8]) -> usize {
    let (head, tail) = text.split_at(text.len().min(3));
    head.iter()
        .position(|&c| c == 0)
        .unwrap_or_else(|| head.len() + tail.iter().position(|&c| c == 0).unwrap_or(tail.len()))
}

// Prove every push fits the backing capacity. Allocator growth and
// driver selection are outside this two-level expansion claim.
pub fn spare_vec<T>() -> Vec<T> {
    Vec::with_capacity(8)
}
pub fn reserved_push<T, A: std::alloc::Allocator>(v: &mut Vec<T, A>, value: T) {
    assert!(v.push_within_capacity(value).is_ok());
}

pub fn checked_reserve<T, A: std::alloc::Allocator>(v: &mut Vec<T, A>, extra: usize) {
    assert!(extra <= v.capacity() - v.len());
}

// The ASCII fixtures must never enter any native-transport or UTF-16 path.
pub fn unexpected_reference(_: &str) -> Result<Option<(std::path::PathBuf, &str)>, String> {
    panic!("unexpected native reference")
}
pub fn unexpected_escape(_: &str) -> Option<String> {
    panic!("unexpected native escape")
}
pub fn unexpected_utf16(_: &[u16]) -> Result<String, std::string::FromUtf16Error> {
    panic!("unexpected UTF-16 response file")
}

// These are the only two inputs that need the general POSIX decoder.
// Check the whole remaining slice, including the separator and tail, before
// applying the transition proved by escaped_word_stops_at_the_outer_tail.
pub fn checked_posix_word<const GNU: bool>(bytes: &[u8], output: &mut Vec<u8>) -> usize {
    assert!(!GNU && output.is_empty() && output.capacity() == 2);
    assert!(bytes.len() == 5 && bytes[0] == b'\\' && bytes[1] == b'@');
    assert!(matches!(bytes[2], b'm' | b'n') && bytes[3] == b' ' && bytes[4] == b'r');
    output.extend_from_slice(&bytes[1..3]);
    3
}

#[kani::proof]
#[kani::unwind(6)]
fn escaped_word_stops_at_the_outer_tail() {
    let missing: bool = kani::any();
    let input = if missing { br"\@m r" } else { br"\@n r" };
    let mut actual = Vec::with_capacity(2);
    let mut expected = Vec::with_capacity(2);
    let consumed = bald_response_bytes::quoting::posix_word::<false>(input, &mut actual);
    assert!(consumed == checked_posix_word::<false>(input, &mut expected));
    assert!(actual == expected);
    kani::cover!(missing, "decoded missing marker");
    kani::cover!(!missing, "decoded readable marker");
}

// Both raw file contents and decoded words in these fixtures must be
// entirely ASCII. Fail the proof if validation ever sees a non-ASCII byte.
fn check_ascii(bytes: &[u8]) {
    let (head, tail) = bytes.split_at(bytes.len().min(3));
    assert!(head.iter().all(u8::is_ascii) && tail.iter().all(u8::is_ascii));
}

pub fn ascii_text(bytes: &[u8]) -> Result<&str, std::str::Utf8Error> {
    check_ascii(bytes);
    // SAFETY: Each checked ASCII byte encodes one valid UTF-8 scalar.
    Ok(unsafe { std::str::from_utf8_unchecked(bytes) })
}

pub fn ascii_file(bytes: Vec<u8>) -> Result<String, std::string::FromUtf8Error> {
    check_ascii(&bytes);
    // SAFETY: The entire unchanged allocation passed the ASCII check.
    Ok(unsafe { String::from_utf8_unchecked(bytes) })
}

// Nothing in these fixtures can request an error diagnostic. Make even
// the construction of one a failure without pulling in its backtrace.
pub fn unexpected_message<M>(_: M) -> anyhow::Error {
    panic!("unexpected response diagnostic")
}
pub fn unexpected_context<C>(_: anyhow::Error, _: C) -> anyhow::Error {
    panic!("unexpected decoder diagnostic")
}
pub fn unexpected_conversion<E>(_: E, _: Option<std::backtrace::Backtrace>) -> anyhow::Error {
    panic!("unexpected conversion diagnostic")
}

// The automatic quoting check searches the complete first file for ':'.
// Compare both short chunks in order so the bound for this byte search
// does not raise the unwind for every other loop in the frame harness.
pub fn first_byte(needle: u8, text: &[u8]) -> Option<usize> {
    let (first, rest) = text.split_at(text.len().min(3));
    first
        .iter()
        .position(|&byte| byte == needle)
        .or_else(|| rest.iter().position(|&byte| byte == needle).map(|at| first.len() + at))
}

#[kani::proof]
#[kani::stub(core::slice::memchr::memchr_naive, first_byte)]
#[kani::stub(bald_native_argv::response::native_reference, unexpected_reference)]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::stub(std::string::String::from_utf16, unexpected_utf16)]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::string::String::from_utf8, ascii_file)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, nul_length)]
#[kani::stub(response::Arguments::tokenize_response, response::token_contract)]
#[kani::unwind(4)]
fn outer_files_produce_exact_response_frames() {
    let case = kani::any_where(|i: &usize| *i < REFERENCES.len());
    response::check_frame(case, 0);
    kani::cover!(case == 0, "ordinary marker");
    kani::cover!(case == 1, "marker naming an empty file");
    kani::cover!(case == 2, "decoded missing marker");
    kani::cover!(case == 3, "decoded readable marker");
    kani::cover!(case == 4, "missing outer file");
}

// Check each child call independently to bound solver memory. Together
// these exhaust the four outer files that produce a nested marker. The
// end-of-harness witnesses require reaching every frame comparison.
#[kani::proof]
#[kani::stub(bald_native_argv::response::native_reference, unexpected_reference)]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::stub(std::string::String::from_utf16, unexpected_utf16)]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::string::String::from_utf8, ascii_file)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, nul_length)]
#[kani::stub(response::Arguments::tokenize_response, response::token_contract)]
#[kani::unwind(4)]
fn ordinary_child_response_has_two_words() {
    response::check_frame(0, 1);
    kani::cover!(true, "ordinary nested text");
}

#[kani::proof]
#[kani::stub(bald_native_argv::response::native_reference, unexpected_reference)]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::stub(std::string::String::from_utf16, unexpected_utf16)]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::string::String::from_utf8, ascii_file)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, nul_length)]
#[kani::stub(response::Arguments::tokenize_response, response::token_contract)]
#[kani::unwind(4)]
fn empty_child_response_still_returns_a_frame() {
    response::check_frame(1, 1);
    kani::cover!(true, "readable empty child");
}

#[kani::proof]
#[kani::stub(bald_native_argv::response::native_reference, unexpected_reference)]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::stub(std::string::String::from_utf16, unexpected_utf16)]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::string::String::from_utf8, ascii_file)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, nul_length)]
#[kani::stub(response::Arguments::tokenize_response, response::token_contract)]
#[kani::unwind(4)]
fn missing_child_response_retains_the_decoded_marker() {
    response::check_frame(2, 1);
    kani::cover!(true, "missing decoded reference");
}

#[kani::proof]
#[kani::stub(bald_native_argv::response::native_reference, unexpected_reference)]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::stub(std::string::String::from_utf16, unexpected_utf16)]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::string::String::from_utf8, ascii_file)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(response::Arguments::response_options, response::discover)]
#[kani::stub(response::Arguments::tokenize_windows_response, response::windows)]
#[kani::stub(response::Arguments::expand_native_response, response::nonempty_native)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, nul_length)]
#[kani::stub(response::Arguments::tokenize_response, response::token_contract)]
#[kani::unwind(4)]
fn decoded_child_response_has_two_words() {
    response::check_frame(3, 1);
    kani::cover!(true, "readable decoded reference");
}

fn check_order(case: usize, expected: &[&str]) -> usize {
    let actual = response::order::expanded(case);
    assert!(actual.iter().len() == expected.len());
    let i = usize::from(kani::any::<u8>());
    kani::assume(i < expected.len());
    let word = actual.iter().nth(i).unwrap();
    let want = expected[i];
    assert!(word.len() == want.len());
    assert!(word.as_bytes()[0] == want.as_bytes()[0]);
    if want.len() == 2 {
        assert!(word.as_bytes()[1] == want.as_bytes()[1]);
    } else {
        assert!(want.len() == 1);
    }
    i
}

#[kani::proof]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::unwind(6)]
fn nested_response_files_splice_tokens_in_place() {
    let i = check_order(0, &["a", "x", "y", "r", "z"]);
    kani::cover!(i == 1, "nested file at the marker");
}

#[kani::proof]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::unwind(6)]
fn empty_child_resumes_the_outer_tokens() {
    let i = check_order(1, &["a", "r", "z"]);
    kani::cover!(i == 1, "empty child resumes outer tokens");
}

#[kani::proof]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::unwind(6)]
fn missing_escaped_marker_stays_literal() {
    let i = check_order(2, &["a", "@m", "r", "z"]);
    kani::cover!(i == 1, "escaped missing reference stays literal");
}

#[kani::proof]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::unwind(6)]
fn escaped_references_preserve_expansion_order() {
    let i = check_order(3, &["a", "x", "y", "r", "z"]);
    kani::cover!(i == 2, "escaped readable reference expands");
}

#[kani::proof]
#[kani::stub(bald_native_argv::escape_response, unexpected_escape)]
#[kani::unwind(6)]
fn missing_outer_file_preserves_the_entire_command() {
    let i = check_order(4, &["a", "@4", "z"]);
    kani::cover!(i == 1, "missing outer file stays literal");
}

// Used by the tokenizer only on short inputs. Return the exact NUL
// position including the absence case, without an iterator loop.
pub fn token_nul(t: &[u8]) -> usize {
    assert!(t.len() <= 5);
    if t.is_empty() || t[0] == 0 {
        return 0;
    }
    if t.len() == 1 || t[1] == 0 {
        return 1;
    }
    if t.len() == 2 || t[2] == 0 {
        return 2;
    }
    if t.len() == 3 || t[3] == 0 {
        return 3;
    }
    if t.len() == 4 || t[4] == 0 {
        return 4;
    }
    5
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, token_nul)]
#[kani::stub(bald_response_bytes::quoting::posix_word, checked_posix_word)]
#[kani::unwind(3)]
fn outer_plain_response_tokens() {
    let case = usize::from(kani::any::<bool>());
    response::actual_tokens(case, 1);
    kani::cover!(case == 0, "ordinary nested marker");
    kani::cover!(case == 1, "empty file marker");
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, token_nul)]
#[kani::stub(bald_response_bytes::quoting::posix_word, checked_posix_word)]
#[kani::unwind(3)]
fn outer_escaped_response_tokens() {
    let case = 2 + usize::from(kani::any::<bool>());
    response::actual_tokens(case, 1);
    kani::cover!(case == 2, "decoded missing marker");
    kani::cover!(case == 3, "decoded readable marker");
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, token_nul)]
#[kani::stub(bald_response_bytes::quoting::posix_word, checked_posix_word)]
#[kani::unwind(3)]
fn nested_response_tokens() {
    let count = response::actual_tokens(0, 2);
    assert!(count == 2);
    kani::cover!(count == 2, "nested text");
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, token_nul)]
#[kani::stub(bald_response_bytes::quoting::posix_word, checked_posix_word)]
#[kani::unwind(3)]
fn decoded_prefix_survives_child_tokens() {
    let count = response::actual_tokens(3, 2);
    assert!(count == 2);
    kani::cover!(count == 2, "nested text with retained decoded prefix");
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, ascii_text)]
#[kani::stub(std::vec::Vec::new, spare_vec)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(std::vec::Vec::reserve, checked_reserve)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error_drop)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(anyhow::Error::msg, unexpected_message)]
#[kani::stub(anyhow::Error::context, unexpected_context)]
#[kani::stub(anyhow::Error::construct_from_std, unexpected_conversion)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_response_bytes::nul_len, token_nul)]
#[kani::stub(bald_response_bytes::quoting::posix_word, checked_posix_word)]
#[kani::unwind(3)]
fn empty_child_has_no_response_tokens() {
    let count = response::actual_tokens(1, 2);
    assert!(count == 0);
    kani::cover!(count == 0, "empty child");
}

// Fail if the proof reaches backtrace formatting, keeping the
// standard library's symbol resolver out of the verifier input.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}
