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
    let mut at = 0;
    let mut quote = Quote::Unquoted;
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
    let mut at = 0;
    let mut quoted = false;
    while at < bytes.len() {
        let start = at;
        while bytes.get(at) == Some(&b'\\') {
            at += 1;
        }
        let (keep, step) =
            windows_step(&mut quoted, at - start, bytes.get(at).copied(), bytes.get(at + 1) == Some(&b'"'));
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
        let mut write = |(slashes, byte)| {
            output.extend(std::iter::repeat_n(b'\\', slashes));
            output.push(byte);
        };
        for &byte in word {
            if let Some(run) = writer.byte(byte) {
                write(run);
            }
        }
        write(writer.close());
    } else {
        for &byte in word {
            posix_byte(output, byte);
        }
        output.push(b'"');
    }
    output.push(b'\n');
}

#[cfg(kani)]
mod proofs;
