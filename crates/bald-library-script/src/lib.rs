//! The linker scripts that stand for a library, such as glibc's `libm.a`:
//! comments, OUTPUT_FORMAT, and lists of file names. Every other script
//! is left to the general parser, which reads these alike.

/// Where a word stands in the text. One in quotes has them at its ends.
#[derive(Clone, Copy)]
pub struct Word {
    pub start: usize,
    pub end: usize,
}

/// A file that INPUT or GROUP names.
pub struct Entry {
    /// The name without quotes.
    pub name: Word,
    pub quoted: bool,
    /// Whether AS_NEEDED holds it.
    pub as_needed: bool,
    /// Which GROUP lists it, from one. Zero for INPUT.
    pub group: u32,
}

/// An OUTPUT_FORMAT command. Its first name is that of x86-64.
pub struct Format {
    /// The names for big and little endian.
    pub others: Option<(Word, Word)>,
    /// How many files the script named before.
    pub before: usize,
}

/// What a script says.
pub struct Script {
    pub formats: Vec<Format>,
    pub entries: Vec<Entry>,
}

/// The groups of a script up to this size have numbers in a u32.
const LONGEST: usize = 0xffff_ffff;

/// The name of the format for x86-64.
pub const FORMAT: &[u8] = b"elf64-x86-64";

/// Read a script that has no other commands.
pub fn read(text: &[u8]) -> Option<Script> {
    if text.len() > LONGEST {
        return None;
    }
    let words = words(text)?;
    let mut script = Script { formats: Vec::new(), entries: Vec::new() };
    let mut groups = 0;
    let mut at = 0;
    while at < words.len() {
        if is(text, &words, at, b";") {
            at += 1;
        } else if is(text, &words, at, b"OUTPUT_FORMAT") {
            let (others, end) = format(text, &words, at + 1)?;
            script.formats.push(Format { others, before: script.entries.len() });
            at = end;
        } else if is(text, &words, at, b"GROUP") {
            groups += 1;
            at = list(text, &words, at + 1, groups, &mut script.entries)?;
        } else if is(text, &words, at, b"INPUT") {
            at = list(text, &words, at + 1, 0, &mut script.entries)?;
        } else {
            return None;
        }
    }
    Some(script)
}

/// Whether the word at this position is this one.
fn is(text: &[u8], words: &[Word], at: usize, name: &[u8]) -> bool {
    at < words.len() && text[words[at].start..words[at].end] == *name
}

/// Read the one or three names of an OUTPUT_FORMAT. Return the last two, and the position behind them.
fn format(text: &[u8], words: &[Word], at: usize) -> Option<(Option<(Word, Word)>, usize)> {
    if !is(text, words, at, b"(") {
        return None;
    }
    let first = format_name(text, words, at + 1)?;
    if text[first.start..first.end] != *FORMAT {
        return None;
    }
    if is(text, words, at + 2, b")") {
        return Some((None, at + 3));
    }
    let big = next_name(text, words, at + 2)?;
    let little = next_name(text, words, at + 4)?;
    if is(text, words, at + 6, b")") { Some((Some((big, little)), at + 7)) } else { None }
}

/// The name of a format behind the comma at this position.
fn next_name(text: &[u8], words: &[Word], at: usize) -> Option<Word> {
    if is(text, words, at, b",") { format_name(text, words, at + 1) } else { None }
}

/// The name of a format at this position, without quotes.
fn format_name(text: &[u8], words: &[Word], at: usize) -> Option<Word> {
    if at >= words.len() {
        return None;
    }
    let name = inside(text, words[at]);
    if name.start < name.end && name_end(text, name.start) == name.end { Some(name) } else { None }
}

/// The word without quotes.
fn inside(text: &[u8], word: Word) -> Word {
    if text[word.start] == b'"' { Word { start: word.start + 1, end: word.end - 1 } } else { word }
}

/// Read a list in parentheses, and return the position after it.
fn list(text: &[u8], words: &[Word], at: usize, group: u32, entries: &mut Vec<Entry>) -> Option<usize> {
    if !is(text, words, at, b"(") {
        return None;
    }
    let mut at = at + 1;
    let mut as_needed = false;
    // GNU ld refuses an empty list, and a comma that is not between two names.
    let mut want = true;
    while at < words.len() {
        if is(text, words, at, b")") {
            if want {
                return None;
            }
            at += 1;
            if !as_needed {
                return Some(at);
            }
            as_needed = false;
        } else if is(text, words, at, b",") {
            if want {
                return None;
            }
            at += 1;
            want = true;
        } else if is(text, words, at, b"AS_NEEDED") {
            if as_needed || !is(text, words, at + 1, b"(") {
                return None;
            }
            at += 2;
            as_needed = true;
            want = true;
        } else {
            let word = words[at];
            let name = inside(text, word);
            let quoted = text[word.start] == b'"';
            if name.start == name.end || !(quoted || is_file(text, word)) {
                return None;
            }
            entries.push(Entry { name, quoted, as_needed, group });
            at += 1;
            want = false;
        }
    }
    None
}

/// Whether GNU ld takes an unquoted word for the name of a file or `-lNAME`.
fn is_file(text: &[u8], word: Word) -> bool {
    let first = text[word.start];
    if first == b'-' {
        return word.end - word.start > 2 && text[word.start + 1] == b'l';
    }
    is_letter(first)
        || first == b'_'
        || first == b'.'
        || first == b'/'
        || first == b'$'
        || first == b'~'
        || first == b'='
}

/// Split a script at its spaces, comments and marks. None if it has
/// other punctuation outside of quotes.
fn words(text: &[u8]) -> Option<Vec<Word>> {
    let mut words = Vec::new();
    let mut at = 0;
    while at < text.len() {
        let byte = text[at];
        if is_space(byte) {
            at += 1;
        } else if is_mark(byte) {
            words.push(Word { start: at, end: at + 1 });
            at += 1;
        } else if byte == b'#' {
            at = line(text, at + 1);
        } else if byte == b'/' && at + 1 < text.len() && text[at + 1] == b'*' {
            at = comment(text, at + 2)?;
        } else if byte == b'"' {
            let end = quote(text, at + 1)?;
            words.push(Word { start: at, end });
            at = end;
        } else {
            let end = name_end(text, at);
            // GNU ld takes a comma behind a name into the name, but not one behind a number.
            if end == at || (end < text.len() && text[end] == b',' && !is_digit(byte)) {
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

fn is_mark(byte: u8) -> bool {
    byte == b'(' || byte == b')' || byte == b',' || byte == b';'
}

/// The position after the comment whose text starts here.
fn comment(text: &[u8], mut at: usize) -> Option<usize> {
    while at < text.len() {
        if text[at] == b'*' && at + 1 < text.len() && text[at + 1] == b'/' {
            return Some(at + 2);
        }
        at += 1;
    }
    None
}

/// The end of the line.
fn line(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && text[at] != b'\n' {
        at += 1;
    }
    at
}

/// The position after the next quote.
fn quote(text: &[u8], mut at: usize) -> Option<usize> {
    while at < text.len() {
        if text[at] == b'"' {
            return Some(at + 1);
        }
        at += 1;
    }
    None
}

/// The position after the letters, digits and `_./+-:=$~` from here on.
fn name_end(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && in_name(text[at]) {
        at += 1;
    }
    at
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn is_letter(byte: u8) -> bool {
    (b'a' <= byte && byte <= b'z') || (b'A' <= byte && byte <= b'Z')
}

#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
fn is_digit(byte: u8) -> bool {
    b'0' <= byte && byte <= b'9'
}

fn in_name(byte: u8) -> bool {
    is_letter(byte)
        || is_digit(byte)
        || byte == b'_'
        || byte == b'.'
        || byte == b'/'
        || byte == b'+'
        || byte == b'-'
        || byte == b':'
        || byte == b'='
        || byte == b'$'
        || byte == b'~'
}
