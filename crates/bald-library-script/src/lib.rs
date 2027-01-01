//! The linker scripts that stand for a library, such as glibc's `libm.a`:
//! comments, lists of file names, and the commands that have no effect
//! on sections. Every other script is left to the general parser, which
//! reads these alike.
use bald_failure::Failure;

pub mod parts;

/// Where a word stands in the text. One in quotes has them at its ends.
#[derive(Clone, Copy)]
pub struct Word {
    pub start: usize,
    pub end: usize,
}

/// A file that INPUT or GROUP names.
#[derive(Clone, Copy)]
pub struct Entry {
    /// The name without quotes.
    pub name: Word,
    pub quoted: bool,
    /// Whether AS_NEEDED holds it.
    pub as_needed: bool,
    /// Whether the GROUP that started last lists it.
    pub grouped: bool,
}

/// What a script says, in its order.
#[derive(Clone, Copy)]
pub enum Item {
    /// The start of a GROUP.
    Group,
    File(Entry),
    /// OUTPUT_FORMAT for x86-64, and its names for big and little endian if it has three.
    Format(Option<(Word, Word)>),
    /// OUTPUT_ARCH for x86-64.
    Arch,
    /// TARGET for x86-64.
    Target,
    /// The directory of a SEARCH_DIR.
    Dir(Word),
    /// The script of an INCLUDE.
    Include(Word),
}

/// The name of the format for x86-64.
pub const FORMAT: &[u8] = b"elf64-x86-64";

/// The name of the architecture.
pub const ARCH: &[u8] = b"i386:x86-64";

/// Read a script that has no other commands. An ASSERT of a number that is not zero says nothing.
pub fn read(text: &[u8]) -> Option<Vec<Item>> {
    let words = words(text)?;
    let mut items = Vec::new();
    let mut at = 0;
    while at < words.len() {
        if is(text, &words, at, b";") {
            at += 1;
        } else if is(text, &words, at, b"GROUP") {
            items.push(Item::Group);
            at = list(text, &words, at + 1, true, &mut items)?;
        } else if is(text, &words, at, b"INPUT") {
            at = list(text, &words, at + 1, false, &mut items)?;
        } else {
            at = other(text, &words, at, &mut items)?;
        }
    }
    Some(items)
}

/// Files inside each other. The general parser reports deeper ones.
const DEPTH: usize = 64;

/// The files of a whole script. Each can hold several more, so a few files could name each other many times.
const FILES: usize = 1000;

/// What takes the parts of a script and of the files that it includes.
pub trait Gather {
    /// The name of an INCLUDE.
    type Source;
    /// Take a part of `text`, the file of this INCLUDE.
    fn take(&mut self, source: Option<&Self::Source>, text: &[u8], item: Item) -> Result<(), Failure>;
    /// Read the file with this name.
    fn include(&mut self, text: &[u8], name: Word) -> Option<(Vec<u8>, Self::Source)>;
}

/// Give `to` the parts of a script in order. Those of a file stand where its INCLUDE does.
/// None if one of the texts has other commands, or if there are too many files.
pub fn gather<G: Gather>(to: &mut G, text: &[u8]) -> Result<(), Failure> {
    let items = read(text).ok_or(Failure::Malformed)?;
    gather_from(to, None, text, &items, 0, DEPTH, FILES).ok_or(Failure::Malformed)?;
    Ok(())
}

/// Give `to` the parts from `at` on. Files can be `depth` deep. Returns how many of the `files` are left.
/// Each call reads a file, so `FILES` bounds the stack.
fn gather_from<G: Gather>(
    to: &mut G,
    source: Option<&G::Source>,
    text: &[u8],
    items: &[Item],
    at: usize,
    depth: usize,
    files: usize,
) -> Option<usize> {
    let at = take_until_include(to, source, text, items, at)?;
    if at >= items.len() {
        return Some(files);
    }
    let item = items[at];
    #[expect(clippy::wildcard_enum_match_arm, reason = "`take_until_include` stops at nothing else")]
    let name = match item {
        Item::Include(name) => name,
        _ => return None,
    };
    if depth == 0 || files == 0 {
        return None;
    }
    let (inner, from) = to.include(text, name)?;
    let parts = read(&inner)?;
    let files = gather_from(to, Some(&from), &inner, &parts, 0, depth - 1, files - 1)?;
    gather_from(to, source, text, items, at + 1, depth, files)
}

/// Give `to` the parts from `at` to the next INCLUDE, and return where that is.
fn take_until_include<G: Gather>(
    to: &mut G,
    source: Option<&G::Source>,
    text: &[u8],
    items: &[Item],
    mut at: usize,
) -> Option<usize> {
    while at < items.len() && !matches!(items[at], Item::Include(_)) {
        to.take(source, text, items[at]).ok()?;
        at += 1;
    }
    Some(at)
}

/// Read one of the other commands, and return the position after it.
fn other(text: &[u8], words: &[Word], at: usize, items: &mut Vec<Item>) -> Option<usize> {
    if is(text, words, at, b"OUTPUT_FORMAT") {
        let (others, end) = format(text, words, at + 1)?;
        items.push(Item::Format(others));
        Some(end)
    } else if is(text, words, at, b"OUTPUT_ARCH") {
        let end = name_in_parens(text, words, at + 1, ARCH)?;
        items.push(Item::Arch);
        Some(end)
    } else if is(text, words, at, b"TARGET") {
        let end = name_in_parens(text, words, at + 1, FORMAT)?;
        items.push(Item::Target);
        Some(end)
    } else if is(text, words, at, b"SEARCH_DIR") {
        let (dir, end) = path_in_parens(text, words, at + 1)?;
        items.push(Item::Dir(dir));
        Some(end)
    } else if is(text, words, at, b"INCLUDE") {
        items.push(Item::Include(path_at(text, words, at + 1)?));
        Some(at + 2)
    } else if is(text, words, at, b"ASSERT") {
        assertion(text, words, at + 1)
    } else {
        None
    }
}

/// Read this name in parentheses.
fn name_in_parens(text: &[u8], words: &[Word], at: usize, name: &[u8]) -> Option<usize> {
    if !is(text, words, at, b"(") || at + 1 >= words.len() {
        return None;
    }
    let word = inside(text, words[at + 1]);
    if text[word.start..word.end] == *name && is(text, words, at + 2, b")") { Some(at + 3) } else { None }
}

/// Read a path in parentheses.
fn path_in_parens(text: &[u8], words: &[Word], at: usize) -> Option<(Word, usize)> {
    if !is(text, words, at, b"(") {
        return None;
    }
    let dir = path_at(text, words, at + 1)?;
    if is(text, words, at + 2, b")") { Some((dir, at + 3)) } else { None }
}

/// The path of a directory or of a script. GNU ld wants quotes around one that starts with `=`.
fn path_at(text: &[u8], words: &[Word], at: usize) -> Option<Word> {
    if at >= words.len() {
        return None;
    }
    let name = inside(text, words[at]);
    if name.start == name.end {
        return None;
    }
    let first = text[words[at].start];
    if first == b'"' || (first != b'-' && first != b'=' && first != b'$' && is_file(text, name)) {
        Some(name)
    } else {
        None
    }
}

/// Read the number and the message of an ASSERT.
fn assertion(text: &[u8], words: &[Word], at: usize) -> Option<usize> {
    if is(text, words, at, b"(")
        && at + 3 < words.len()
        && is_positive(text, words[at + 1])
        && is(text, words, at + 2, b",")
        && text[words[at + 3].start] == b'"'
        && is(text, words, at + 4, b")")
    {
        Some(at + 5)
    } else {
        None
    }
}

/// Whether a word is a number that does not start with zero and has at most 64 bits.
fn is_positive(text: &[u8], word: Word) -> bool {
    if text[word.start] == b'0' || word.end - word.start > 19 {
        return false;
    }
    let mut at = word.start;
    while at < word.end {
        if !is_digit(text[at]) {
            return false;
        }
        at += 1;
    }
    true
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
fn list(text: &[u8], words: &[Word], at: usize, grouped: bool, items: &mut Vec<Item>) -> Option<usize> {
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
            items.push(Item::File(Entry { name, quoted, as_needed, grouped }));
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
