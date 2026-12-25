//! Whether a file that GNU ld finds for `-l`, or for a name in a library
//! script, is for the machine of the link. GNU ld skips the others and searches on.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
use alloc::vec::Vec;

/// The ELF class, byte order and machine field of an object.
pub type Machine = [u8; 4];

/// The parts of a file that the answer depends on. None if the file ends before.
pub trait Library: Sized {
    /// The 20 bytes from here on.
    fn head(&mut self, at: usize) -> Option<[u8; 20]>;
    /// The 60 bytes from here on.
    fn header(&mut self, at: usize) -> Option<[u8; 60]>;
    /// So many bytes from here on.
    fn bytes(&mut self, at: usize, size: usize) -> Option<Vec<u8>>;
    /// The whole file.
    fn text(&mut self) -> Option<Vec<u8>>;
    /// The file with this name, which a relative one has next to this file.
    fn beside(&mut self, name: &[u8]) -> Option<Self>;
}

const ELF: &[u8] = b"\x7fELF";
const ARCHIVE: &[u8] = b"!<arch>\n";
const THIN: &[u8] = b"!<thin>\n";
const COMMAND: &[u8] = b"OUTPUT_FORMAT";

/// What the search finds at a path.
pub enum Found<L> {
    /// No file, or a directory.
    Nothing,
    /// A file with less than 20 bytes, or one that can't be read.
    Unread,
    /// A file and its first bytes.
    File([u8; 20], L),
}

/// Whether the search ends at this path. It leaves a file that it can't read to a later stage, which reports it.
pub fn takes<L: Library>(wanted: Machine, format: &[u8], alias: &[u8], found: &mut Found<L>) -> bool {
    match found {
        Found::Nothing => false,
        Found::Unread => true,
        Found::File(first, file) => suits(wanted, format, alias, first, file),
    }
}

/// Whether the search takes the file whose first bytes these are. A file that
/// a later stage refuses is taken. The output format has two names on SuperH.
pub fn suits<L: Library>(wanted: Machine, format: &[u8], alias: &[u8], first: &[u8; 20], file: &mut L) -> bool {
    if first[..8] == *THIN {
        return thin_suits(wanted, file);
    }
    if first[..8] == *ARCHIVE {
        return archive_suits(wanted, file);
    }
    if first[..4] == *ELF {
        return object_suits(wanted, first);
    }
    if has_zero(first) {
        return true;
    }
    match file.text() {
        Some(text) => script_suits(&text, format, alias),
        None => true,
    }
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
        Some(at) => object_at(wanted, file, at),
        None => true,
    }
}

fn object_at<L: Library>(wanted: Machine, file: &mut L, at: usize) -> bool {
    match file.head(at) {
        Some(first) => object_suits(wanted, &first),
        None => true,
    }
}

/// The first member of a thin archive is another file, or a member of one.
fn thin_suits<L: Library>(wanted: Machine, file: &mut L) -> bool {
    match thin_member(file, THIN.len()) {
        Some(member) => match file.beside(&member.names[member.start..member.end]) {
            Some(mut other) => {
                if member.origin == 0 {
                    object_at(wanted, &mut other, 0)
                } else {
                    nested_suits(wanted, &mut other, member.origin)
                }
            }
            None => true,
        },
        None => true,
    }
}

/// The same for the member of a regular archive whose header is here.
fn nested_suits<L: Library>(wanted: Machine, file: &mut L, at: usize) -> bool {
    match nested_member(file, at) {
        Some(at) => object_at(wanted, file, at),
        None => true,
    }
}

fn nested_member<L: Library>(file: &mut L, at: usize) -> Option<usize> {
    let first = file.head(0)?;
    if first[..8] != *ARCHIVE {
        return None;
    }
    let header = header_at(file, at)?;
    contents(&header, at.checked_add(60)?)
}

fn header_at<L: Library>(file: &mut L, at: usize) -> Option<[u8; 60]> {
    let header = file.header(at)?;
    if header[58] == b'`' && header[59] == b'\n' { Some(header) } else { None }
}

/// A member of a thin archive.
struct Thin {
    /// The file with its contents has the name between these positions.
    names: Vec<u8>,
    start: usize,
    end: usize,
    /// Where the header of the member is, if the file is an archive, or 0.
    origin: usize,
}

fn thin_member<L: Library>(file: &mut L, mut at: usize) -> Option<Thin> {
    let mut names = Vec::new();
    loop {
        let header = header_at(file, at)?;
        let start = at.checked_add(60)?;
        if !is_index(&header) {
            return if header[0] == b'/' { long_name(&header, names) } else { Some(short_name(file.bytes(at, 16)?)) };
        }
        let size = number(&header, 48, 58)?;
        if header[1] == b'/' {
            names = file.bytes(start, size)?;
        }
        at = next(start, size)?;
    }
}

/// The name in a header, or the one in the table that the header points to.
fn long_name(header: &[u8; 60], names: Vec<u8>) -> Option<Thin> {
    let stop = digits_end(header, 1, 16);
    let start = value(header, 1, stop)?;
    if start >= names.len() {
        return None;
    }
    let origin =
        if stop < 16 && header[stop] == b':' { value(header, stop + 1, digits_end(header, stop + 1, 16))? } else { 0 };
    let end = long_name_end(&names, start);
    Some(Thin { names, start, end, origin })
}

/// A line of the table, without the slash that ends most of them.
fn long_name_end(names: &[u8], start: usize) -> usize {
    let mut at = start;
    while at < names.len() && names[at] != 0 {
        if names[at] == b'\n' {
            return if at > start && names[at - 1] == b'/' { at - 1 } else { at };
        }
        at += 1;
    }
    at
}

fn short_name(names: Vec<u8>) -> Thin {
    let mut end = find(&names, 0);
    if end == names.len() {
        end = find(&names, b'/');
    }
    if end == names.len() {
        end = find(&names, b' ');
    }
    Thin { names, start: 0, end, origin: 0 }
}

/// The position of the first such byte, or the end.
fn find(text: &[u8], byte: u8) -> usize {
    let mut at = 0;
    while at < text.len() && text[at] != byte {
        at += 1;
    }
    at
}

/// Where the contents of the first member start, from this header on.
fn first_member<L: Library>(file: &mut L, mut at: usize) -> Option<usize> {
    loop {
        let header = header_at(file, at)?;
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
fn number(header: &[u8; 60], at: usize, end: usize) -> Option<usize> {
    let stop = digits_end(header, at, end);
    if stop > at && only_spaces(header, stop, end) { value(header, at, stop) } else { None }
}

/// The position of the first byte from here on that is no digit, or the end.
fn digits_end(header: &[u8; 60], mut at: usize, end: usize) -> usize {
    while at < end && is_digit(header[at]) {
        at += 1;
    }
    at
}

/// The value of these digits.
fn value(header: &[u8; 60], mut at: usize, end: usize) -> Option<usize> {
    let mut value = 0usize;
    while at < end {
        value = value.checked_mul(10)?.checked_add((header[at] - b'0') as usize)?;
        at += 1;
    }
    Some(value)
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
