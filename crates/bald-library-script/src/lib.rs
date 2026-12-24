//! The linker scripts that stand for a library, such as glibc's `libm.a`:
//! comments, OUTPUT_FORMAT, and lists of plain file names. Every other script
//! is left to the general parser, which reads these alike.

/// Where a word stands in the text.
#[derive(Clone, Copy)]
pub struct Word {
    pub start: usize,
    pub end: usize,
}

/// A file that INPUT or GROUP names.
pub struct Entry {
    pub name: Word,
    /// Whether AS_NEEDED holds it.
    pub as_needed: bool,
    /// Which GROUP lists it, from one. Zero for INPUT.
    pub group: u32,
}

/// Longer scripts are left to the general parser.
const LONGEST: usize = 0x10000;

/// The name of the only format, for x86-64.
pub const FORMAT: &[u8] = b"elf64-x86-64";

/// The files of such a script, and whether it names the format first.
pub fn read(text: &[u8]) -> Option<(bool, Vec<Entry>)> {
    if text.len() > LONGEST {
        return None;
    }
    let words = words(text)?;
    let format = is_format(text, &words);
    let entries = lists(text, &words, if format { 4 } else { 0 })?;
    if entries.is_empty() { None } else { Some((format, entries)) }
}

/// Whether the word at this position is this one.
fn is(text: &[u8], words: &[Word], at: usize, name: &[u8]) -> bool {
    at < words.len() && text[words[at].start..words[at].end] == *name
}

/// Whether the words start with `OUTPUT_FORMAT(elf64-x86-64)`.
fn is_format(text: &[u8], words: &[Word]) -> bool {
    is(text, words, 0, b"OUTPUT_FORMAT")
        && is(text, words, 1, b"(")
        && is(text, words, 2, FORMAT)
        && is(text, words, 3, b")")
}

/// Read the INPUT and GROUP commands from here to the end.
fn lists(text: &[u8], words: &[Word], mut at: usize) -> Option<Vec<Entry>> {
    let mut entries = Vec::new();
    let mut groups = 0;
    while at < words.len() {
        let group = is(text, words, at, b"GROUP");
        if !group && !is(text, words, at, b"INPUT") {
            return None;
        }
        if group {
            groups += 1;
        }
        at = list(text, words, at + 1, if group { groups } else { 0 }, &mut entries)?;
    }
    Some(entries)
}

/// Read a list in parentheses, and return the position after it.
fn list(text: &[u8], words: &[Word], at: usize, group: u32, entries: &mut Vec<Entry>) -> Option<usize> {
    if !is(text, words, at, b"(") {
        return None;
    }
    let mut at = at + 1;
    let mut as_needed = false;
    // GNU ld refuses an empty list.
    let mut empty = true;
    while at < words.len() {
        if is(text, words, at, b")") {
            if empty {
                return None;
            }
            at += 1;
            if !as_needed {
                return Some(at);
            }
            as_needed = false;
        } else if is(text, words, at, b"AS_NEEDED") {
            if as_needed || !is(text, words, at + 1, b"(") {
                return None;
            }
            at += 2;
            as_needed = true;
            empty = true;
        } else {
            let name = words[at];
            if !is_name(text, name) {
                return None;
            }
            entries.push(Entry { name, as_needed, group });
            at += 1;
            empty = false;
        }
    }
    None
}

/// Whether both parsers take the word for the name of a file or `-lNAME`.
/// Names in capitals could be commands.
fn is_name(text: &[u8], word: Word) -> bool {
    let first = text[word.start];
    if first == b'-' {
        return word.end - word.start > 2 && text[word.start + 1] == b'l';
    }
    first == b'/' || first == b'.' || first == b'_' || is_lower(first)
}

/// Split a script at its spaces, comments and parentheses. None if it has
/// other punctuation or bytes that are not ASCII.
fn words(text: &[u8]) -> Option<Vec<Word>> {
    let mut words = Vec::new();
    let mut at = 0;
    while at < text.len() {
        let byte = text[at];
        if is_space(byte) {
            at += 1;
        } else if byte == b'(' || byte == b')' {
            words.push(Word { start: at, end: at + 1 });
            at += 1;
        } else if byte == b'/' && at + 1 < text.len() && text[at + 1] == b'*' {
            at = comment(text, at + 2)?;
        } else {
            let end = name_end(text, at);
            if end == at {
                return None;
            }
            words.push(Word { start: at, end });
            at = end;
        }
    }
    Some(words)
}

fn is_space(byte: u8) -> bool {
    byte == b' ' || byte == b'\n' || byte == b'\t' || byte == b'\r'
}

/// The position after the comment whose text starts here.
fn comment(text: &[u8], mut at: usize) -> Option<usize> {
    while at < text.len() {
        if text[at] == b'*' && at + 1 < text.len() && text[at + 1] == b'/' {
            return Some(at + 2);
        }
        if text[at] >= 128 {
            return None;
        }
        at += 1;
    }
    None
}

/// The position after the letters, digits and `_./+-` from here on.
fn name_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && in_name(text[at]) {
        at += 1;
    }
    at
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn is_lower(byte: u8) -> bool {
    b'a' <= byte && byte <= b'z'
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn in_name(byte: u8) -> bool {
    is_lower(byte)
        || (b'A' <= byte && byte <= b'Z')
        || (b'0' <= byte && byte <= b'9')
        || byte == b'_'
        || byte == b'.'
        || byte == b'/'
        || byte == b'+'
        || byte == b'-'
}
