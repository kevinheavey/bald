//! Response-file words as written into reproducers and read by both tokenizers.
use crate::{response_whitespace, windows_response_whitespace};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Quote {
    Unquoted,
    Single,
    Double,
}

/// Bytes consumed after a run of Windows backslashes, or from the current
/// POSIX byte. Zero means the next byte is a word boundary or EOF.
struct Step {
    consumed: usize,
    literal: Option<u8>,
}

/// The same classification drives plain span scanning and quoted decoding.
/// Non-ASCII bytes, including all UTF-8 continuation bytes, are plain.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PosixByte {
    Plain,
    Space,
    Syntax,
}

const fn classify(gnu: bool) -> [PosixByte; 256] {
    let mut table = [PosixByte::Plain; 256];
    let mut i = 0;
    while i < table.len() {
        let byte = i as u8;
        if response_whitespace(byte, gnu) {
            table[i] = PosixByte::Space;
        } else if matches!(byte, b'"' | b'\'' | b'\\') {
            table[i] = PosixByte::Syntax;
        }
        i += 1;
    }
    table
}

#[inline]
pub fn posix_byte_kind<const GNU: bool>(byte: u8) -> PosixByte {
    const GNU_BYTES: [PosixByte; 256] = classify(true);
    const POSIX_BYTES: [PosixByte; 256] = classify(false);
    let table = if GNU { &GNU_BYTES } else { &POSIX_BYTES };
    table[usize::from(byte)]
}

fn posix_step<const GNU: bool>(quote: &mut Quote, byte: u8, next: impl FnOnce() -> Option<u8>) -> Step {
    let kind = posix_byte_kind::<GNU>(byte);
    if kind == PosixByte::Plain {
        return Step { consumed: 1, literal: Some(byte) };
    }
    if *quote == Quote::Unquoted && kind == PosixByte::Space {
        return Step { consumed: 0, literal: None };
    }
    if byte == b'\\' {
        let next = next();
        let escapes = !GNU
            || match quote {
                Quote::Unquoted => true,
                Quote::Single => false,
                Quote::Double => matches!(next, None | Some(b'\\' | b'"' | b'$' | b'`' | b'\n')),
            };
        if escapes {
            return match next {
                Some(value) => Step { consumed: 2, literal: (!(GNU && value == b'\n')).then_some(value) },
                None => Step { consumed: 1, literal: (!GNU).then_some(byte) },
            };
        }
    }
    *quote = match (*quote, byte) {
        (Quote::Unquoted, b'\'') => Quote::Single,
        (Quote::Unquoted, b'"') => Quote::Double,
        (Quote::Single, b'\'') | (Quote::Double, b'"') => Quote::Unquoted,
        _ => return Step { consumed: 1, literal: Some(byte) },
    };
    Step { consumed: 1, literal: None }
}

/// Decode one word beginning at a non-separator. The returned length leaves
/// the next unquoted separator for the outer tokenizer.
pub fn posix_word<const GNU: bool>(bytes: &[u8], output: &mut Vec<u8>) -> usize {
    posix_tail::<GNU>(bytes, output, Quote::Unquoted)
}

fn posix_tail<const GNU: bool>(bytes: &[u8], output: &mut Vec<u8>, mut quote: Quote) -> usize {
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        let step = posix_step::<GNU>(&mut quote, byte, || bytes.get(at + 1).copied());
        if step.consumed == 0 {
            break;
        }
        if let Some(byte) = step.literal {
            output.push(byte);
        }
        at += step.consumed;
    }
    at
}

fn windows_step(quoted: &mut bool, slashes: usize, next: Option<u8>, double_quote: bool) -> (usize, Step) {
    match next {
        Some(b'"') => {
            let step = if !slashes.is_multiple_of(2) {
                Step { consumed: 1, literal: Some(b'"') }
            } else if *quoted && double_quote {
                Step { consumed: 2, literal: Some(b'"') }
            } else {
                *quoted = !*quoted;
                Step { consumed: 1, literal: None }
            };
            (slashes / 2, step)
        }
        Some(byte) if *quoted || !windows_response_whitespace(byte) => (slashes, Step { consumed: 1, literal: next }),
        _ => (slashes, Step { consumed: 0, literal: None }),
    }
}

pub fn windows_word(bytes: &[u8], output: &mut Vec<u8>) -> usize {
    windows_tail(bytes, output, false)
}

fn skip_backslashes(bytes: &[u8], mut at: usize) -> usize {
    while at < bytes.len() && bytes[at] == b'\\' {
        at += 1;
    }
    at
}

fn windows_tail(bytes: &[u8], output: &mut Vec<u8>, mut quoted: bool) -> usize {
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        at = skip_backslashes(bytes, at);
        let (keep, step) =
            windows_step(&mut quoted, at - start, bytes.get(at).copied(), bytes.get(at + 1).copied() == Some(b'"'));
        output.extend_from_slice(&bytes[start..start + keep]);
        if let Some(byte) = step.literal {
            output.push(byte);
        }
        at += step.consumed;
        if step.consumed == 0 {
            break;
        }
    }
    at
}

#[derive(Default)]
struct WindowsWriter {
    pending: usize,
}

impl WindowsWriter {
    fn byte(&mut self, byte: u8) -> Option<(usize, u8)> {
        if byte == b'\\' {
            self.pending += 1;
            return None;
        }
        let slashes = std::mem::take(&mut self.pending);
        Some((if byte == b'"' { slashes * 2 + 1 } else { slashes }, byte))
    }

    fn close(self) -> (usize, u8) {
        (self.pending * 2, b'"')
    }
}

fn windows_run(output: &mut Vec<u8>, slashes: usize, byte: u8) {
    output.resize(output.len() + slashes, b'\\');
    output.push(byte);
}

fn posix_byte(output: &mut Vec<u8>, byte: u8) {
    if matches!(byte, b'\\' | b'"') {
        output.push(b'\\');
    }
    output.push(byte);
}

/// Append a double-quoted word and its separator. The caller supplies the
/// native bytes of one OS argument (which cannot contain a NUL).
pub fn write_argument(output: &mut Vec<u8>, word: &[u8], windows: bool) {
    output.push(b'"');
    if windows {
        let mut writer = WindowsWriter::default();
        for &byte in word {
            if let Some((slashes, byte)) = writer.byte(byte) {
                windows_run(output, slashes, byte);
            }
        }
        let (slashes, quote) = writer.close();
        windows_run(output, slashes, quote);
    } else {
        for &byte in word {
            posix_byte(output, byte);
        }
        output.push(b'"');
    }
    output.push(b'\n');
}

// Find the first escape, closing quote or end of input. Only an entire
// word followed by a common separator (or EOF) can borrow this text.
#[inline]
fn quoted_prefix(bytes: &[u8], prefix: usize, windows: bool) -> Option<(usize, bool)> {
    if !opens_quote(bytes, prefix, windows) {
        return None;
    }
    let quote = bytes[prefix];
    let end = quoted_end(bytes, prefix + 1, quote);
    Some((end, prefix == 0 && ends_word(bytes, end, quote)))
}

/// A run of Windows backslashes must be decoded with the quote after it.
fn opens_quote(bytes: &[u8], at: usize, windows: bool) -> bool {
    let quote = bytes[at];
    if windows { quote == b'"' && (at == 0 || bytes[at - 1] != b'\\') } else { quote == b'"' || quote == b'\'' }
}

fn ends_word(bytes: &[u8], at: usize, quote: u8) -> bool {
    at < bytes.len() && bytes[at] == quote && (at + 1 == bytes.len() || response_whitespace(bytes[at + 1], false))
}

fn quoted_end(bytes: &[u8], mut at: usize, quote: u8) -> usize {
    while at < bytes.len() && bytes[at] != quote && bytes[at] != b'\\' {
        at += 1;
    }
    at
}

/// Location of the text of one argument after removing quotes and escapes.
pub enum Word {
    Input(std::ops::Range<usize>),
    Decoded(std::ops::Range<usize>),
}

/// Finish the word beginning at `start`. The caller has scanned up to
/// the first quote (or POSIX backslash). Leave the cursor at the next
/// separator or the end of the input, just as the full decoder does.
#[inline]
pub fn response_word<const GNU: bool>(
    input: &[u8],
    start: usize,
    cursor: &mut usize,
    windows: bool,
    decoded: &mut Vec<u8>,
) -> Word {
    let bytes = &input[start..];
    let prefix = *cursor - start;
    let from = decoded.len();
    if let Some((end, borrowed)) = quoted_prefix(bytes, prefix, windows) {
        if borrowed {
            *cursor = start + end + 1;
            return Word::Input(start + 1..start + end);
        }

        // Copy the part already scanned, omitting the opening quote. The
        // next byte can still escape a character or close the quoted part.
        // Reserve once for a small file. A single escaped word in a large
        // file should not preallocate space for all the other arguments.
        if decoded.capacity() == 0 {
            decoded.reserve(bytes.len().min(256));
        }
        if prefix != 0 {
            decoded.extend_from_slice(&bytes[..prefix]);
        }
        decoded.extend_from_slice(&bytes[prefix + 1..end]);
        let tail = &bytes[end..];
        let rest = if windows {
            windows_tail(tail, decoded, true)
        } else {
            let state = if bytes[prefix] == b'"' { Quote::Double } else { Quote::Single };
            posix_tail::<GNU>(tail, decoded, state)
        };
        *cursor = start + end + rest;
    } else {
        *cursor = start + if windows { windows_word(bytes, decoded) } else { posix_word::<GNU>(bytes, decoded) };
    }
    // A file whose decoded buffer stays empty need not retain it.
    if decoded.is_empty() { Word::Input(start..start) } else { Word::Decoded(from..decoded.len()) }
}

/// The end of the bytes of one kind from `at` on.
fn kind_end<const GNU: bool>(bytes: &[u8], mut at: usize, kind: PosixByte) -> usize {
    while at < bytes.len() && posix_byte_kind::<GNU>(bytes[at]) == kind {
        at += 1;
    }
    at
}

/// The words of a POSIX response file. Only words with quotes or backslashes
/// can need `decoded`. All others stay in the input.
pub fn posix_words<const GNU: bool>(bytes: &[u8], decoded: &mut Vec<u8>) -> Vec<Word> {
    let mut words = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        at = kind_end::<GNU>(bytes, start, PosixByte::Plain);
        let ends = at == bytes.len() || posix_byte_kind::<GNU>(bytes[at]) == PosixByte::Space;
        if !ends {
            words.push(response_word::<GNU>(bytes, start, &mut at, false, decoded));
        } else if start < at {
            words.push(Word::Input(start..at));
        } else {
            at = kind_end::<GNU>(bytes, at, PosixByte::Space);
        }
    }
    words
}

#[test]
fn resuming_after_a_quoted_prefix_matches_the_full_decoders() {
    fn check<const GNU: bool>(text: &str, windows: bool) {
        let Some(prefix) =
            text.bytes().position(|b| if windows { b == b'"' } else { posix_byte_kind::<GNU>(b) != PosixByte::Plain })
        else {
            return;
        };
        let input = format!("first {text}");
        let start = 6;
        let mut expected = Vec::new();
        let consumed = if windows {
            windows_word(text.as_bytes(), &mut expected)
        } else {
            posix_word::<GNU>(text.as_bytes(), &mut expected)
        };
        let mut decoded = b"prior".to_vec();
        let mut cursor = start + prefix;
        let bytes = input.as_bytes();
        let actual = match response_word::<GNU>(bytes, start, &mut cursor, windows, &mut decoded) {
            Word::Input(range) => &bytes[range],
            Word::Decoded(range) => &decoded[range],
        };
        assert_eq!(cursor, start + consumed, "{text:?}");
        assert_eq!(&decoded[..5], b"prior");
        assert_eq!(actual, expected, "{text:?}");
    }

    for text in [
        r#""a\"b" c"#,
        r#""a"b"#,
        r#""a""b" c"#,
        r#""a"#,
        r#"foo"bar"baz"#,
        r#"a\"b c"#,
        r#"a\\"b c""#,
        r#""a b\\" c"#,
        r#"''x"#,
        "'a\\'b' c",
        "p\"γ\\\nλ\" tail",
        "p'文\\字'\u{b}q",
        "\"x\0y\" z",
        "\"🙂",
        "starts\\",
    ] {
        check::<false>(text, false);
        check::<true>(text, false);
        check::<false>(text, true);
    }
}

#[test]
fn a_single_quoted_word_borrows_its_text() {
    for text in ["''", "\"a b\"", "'文 字'", "\"\"", "\"a\0b\""] {
        for suffix in ["", " next", "\r\n", "\t\""] {
            let input = format!("{text}{suffix}");
            for windows in [true, false] {
                if windows && text.starts_with('\'') {
                    continue;
                }
                let mut output = Vec::new();
                let mut cursor = 0;
                let word = response_word::<false>(input.as_bytes(), 0, &mut cursor, windows, &mut output);
                let Word::Input(range) = word else { panic!("copied {text:?}") };
                assert_eq!(range, 1..text.len() - 1);
                assert_eq!(cursor, text.len());
                assert_eq!(output.capacity(), 0);
            }
        }
    }
}
