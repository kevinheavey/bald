//! Whether a file that GNU ld finds for `-l`, or for a name in a library
//! script, is for the machine of the link. GNU ld skips the others and searches on.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
use alloc::vec::Vec;

/// The ELF class, byte order and machine field of an object.
pub type Machine = [u8; 4];

/// The parts of a file that the answer depends on. None if the file ends before.
pub trait Library {
    /// The 20 bytes from here on.
    fn head(&mut self, at: usize) -> Option<[u8; 20]>;
    /// The 60 bytes from here on.
    fn header(&mut self, at: usize) -> Option<[u8; 60]>;
    /// The whole file.
    fn text(&mut self) -> Option<Vec<u8>>;
}

const ELF: &[u8] = b"\x7fELF";
const ARCHIVE: &[u8] = b"!<arch>\n";
const THIN: &[u8] = b"!<thin>\n";
const COMMAND: &[u8] = b"OUTPUT_FORMAT";

/// Whether the search takes the file whose first bytes these are. A file that
/// a later stage refuses is taken. None for a thin archive, whose first
/// member is another file. The output format has two names on SuperH.
pub fn suits<L: Library>(wanted: Machine, format: &[u8], alias: &[u8], first: &[u8; 20], file: &mut L) -> Option<bool> {
    if first[..8] == *THIN {
        return None;
    }
    if first[..8] == *ARCHIVE {
        return Some(archive_suits(wanted, file));
    }
    if first[..4] == *ELF {
        return Some(object_suits(wanted, first));
    }
    if has_zero(first) {
        return Some(true);
    }
    Some(match file.text() {
        Some(text) => script_suits(&text, format, alias),
        None => true,
    })
}

/// Whether these bytes cannot start a script.
fn has_zero(first: &[u8; 20]) -> bool {
    let mut at = 0;
    while at < 20 {
        if first[at] == 0 {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether a file that starts so is an object for this machine, or no object.
pub fn object_suits(wanted: Machine, first: &[u8; 20]) -> bool {
    first[..4] != *ELF
        || first[4] == wanted[0] && first[5] == wanted[1] && first[18] == wanted[2] && first[19] == wanted[3]
}

/// GNU ld judges an archive by its first member.
fn archive_suits<L: Library>(wanted: Machine, file: &mut L) -> bool {
    match first_member(file, ARCHIVE.len()) {
        Some(at) => match file.head(at) {
            Some(first) => object_suits(wanted, &first),
            None => true,
        },
        None => true,
    }
}

/// Where the contents of the first member start, from this header on.
fn first_member<L: Library>(file: &mut L, mut at: usize) -> Option<usize> {
    loop {
        let header = file.header(at)?;
        if header[58] != b'`' || header[59] != b'\n' {
            return None;
        }
        let start = at.checked_add(60)?;
        if !is_skipped(file, &header, start)? {
            return contents(&header, start);
        }
        at = next(start, number(&header, 48, 58)?)?;
    }
}

/// Where the contents of a member start, whose header ends here. BSD tools
/// put a long name in front of them.
fn contents(header: &[u8; 60], start: usize) -> Option<usize> {
    if has_bsd_name(header) { start.checked_add(number(header, 3, 16)?) } else { Some(start) }
}

/// Whether this is no member, but a symbol index or the long names.
fn is_skipped<L: Library>(file: &mut L, header: &[u8; 60], start: usize) -> Option<bool> {
    if has_bsd_name(header) {
        let name = file.head(start)?;
        Some(name[..9] == *b"__.SYMDEF")
    } else {
        Some(is_index(header))
    }
}

/// The position of the next header, which is even.
fn next(start: usize, size: usize) -> Option<usize> {
    start.checked_add(size)?.checked_add(size % 2)
}

fn has_bsd_name(header: &[u8; 60]) -> bool {
    header[..3] == *b"#1/"
}

/// Whether a header is of a symbol index or of the long names.
fn is_index(header: &[u8; 60]) -> bool {
    header[..16] == *b"/               "
        || header[..16] == *b"//              "
        || header[..16] == *b"/SYM64/         "
        || header[..16] == *b"/<ECSYMBOLS>/   "
        || header[..9] == *b"__.SYMDEF"
}

/// A decimal number, followed by spaces up to the end.
fn number(header: &[u8; 60], mut at: usize, end: usize) -> Option<usize> {
    if !is_digit(header[at]) {
        return None;
    }
    let mut value = 0usize;
    while at < end && is_digit(header[at]) {
        value = value.checked_mul(10)?.checked_add((header[at] - b'0') as usize)?;
        at += 1;
    }
    if only_spaces(header, at, end) { Some(value) } else { None }
}

fn only_spaces(header: &[u8; 60], mut at: usize, end: usize) -> bool {
    while at < end {
        if header[at] != b' ' {
            return false;
        }
        at += 1;
    }
    true
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn is_digit(byte: u8) -> bool {
    b'0' <= byte && byte <= b'9'
}

/// Whether each OUTPUT_FORMAT of a script names the output format first. GNU
/// ld compares names, so one that it does not know does not suit. It reads
/// words here, whatever commands they are in.
pub fn script_suits(text: &[u8], format: &[u8], alias: &[u8]) -> bool {
    let mut at = 0;
    // How many words of `OUTPUT_FORMAT (` stand before this one.
    let mut said = 0u8;
    while at < text.len() {
        let byte = text[at];
        if is_space(byte) {
            at += 1;
        } else if starts_comment(text, at) {
            at = comment_end(text, at + 2);
        } else if byte == b'#' {
            at = line_end(text, at + 1);
        } else if byte == b'"' {
            let end = quote_end(text, at + 1);
            if end == text.len() {
                return true;
            }
            if said == 2 && !fits(&text[at + 1..end], format, alias) {
                return false;
            }
            said = 0;
            at = end + 1;
        } else if starts_name(byte) {
            let end = name_end(text, at);
            let word = &text[at..end];
            if said == 2 && !fits(word, format, alias) {
                return false;
            }
            said = if is_command(word) { 1 } else { 0 };
            at = end;
        } else {
            said = if said == 1 && byte == b'(' { 2 } else { 0 };
            at += 1;
        }
    }
    true
}

fn is_command(word: &[u8]) -> bool {
    *word == *COMMAND
}

fn fits(name: &[u8], format: &[u8], alias: &[u8]) -> bool {
    *name == *format || *name == *alias
}

fn starts_comment(text: &[u8], at: usize) -> bool {
    text[at] == b'/' && at + 1 < text.len() && text[at + 1] == b'*'
}

fn is_space(byte: u8) -> bool {
    byte == b' ' || byte == b'\n' || byte == b'\t' || byte == b'\r'
}

/// The position after the comment whose text starts here, or the end.
fn comment_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() {
        if text[at] == b'*' && at + 1 < text.len() && text[at + 1] == b'/' {
            return at + 2;
        }
        at += 1;
    }
    at
}

/// The position of the next line break, or the end.
fn line_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && text[at] != b'\n' {
        at += 1;
    }
    at
}

/// The position of the next quote, or the end. GNU ld knows no escapes.
fn quote_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && text[at] != b'"' {
        at += 1;
    }
    at
}

fn name_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && in_name(text[at]) {
        at += 1;
    }
    at
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn starts_name(byte: u8) -> bool {
    (b'a' <= byte && byte <= b'z')
        || (b'A' <= byte && byte <= b'Z')
        || byte == b'_'
        || byte == b'/'
        || byte == b'.'
        || byte == b'\\'
        || byte == b'$'
        || byte == b'~'
}

fn in_name(byte: u8) -> bool {
    starts_name(byte)
        || is_digit(byte)
        || byte == b'-'
        || byte == b'+'
        || byte == b'='
        || byte == b':'
        || byte == b','
        || byte == b'['
        || byte == b']'
}
