//! Words of a text stub. A position is an offset into its bytes. `None` stands for a layout that TAPI doesn't
//! write, which another reader takes.

/// Past the spaces from `at`.
pub(crate) fn spaces(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && text[at] == b' ' {
        at += 1;
    }
    at
}

/// Past the spaces and line ends from `at`.
fn blank(text: &[u8], mut at: usize) -> usize {
    while at < text.len() && (text[at] == b' ' || text[at] == b'\n') {
        at += 1;
    }
    at
}

/// `end` without the spaces before it, down to `start`.
fn trim(text: &[u8], start: usize, mut end: usize) -> usize {
    while end > start && text[end - 1] == b' ' {
        end -= 1;
    }
    end
}

/// Whether a scalar without quotes may start with `byte`. Some of these mean something in YAML.
fn plain(byte: u8) -> bool {
    !matches!(
        byte,
        b'\n'
            | b'['
            | b']'
            | b'{'
            | b'}'
            | b','
            | b'&'
            | b'*'
            | b'!'
            | b'|'
            | b'>'
            | b'%'
            | b'`'
            | b'@'
            | b'-'
            | b'?'
            | b':'
            | b'\''
            | b'"'
    )
}

/// The offset past the quoted text that starts at `at`. It has no escapes and ends on its line.
fn quoted(text: &[u8], at: usize) -> Option<usize> {
    let start = at + 1;
    let end = start + memchr::memchr(text[at], &text[start..])?;
    if end == start || memchr::memchr2(b'\\', b'\n', &text[start..end]).is_some() {
        return None;
    }
    Some(end + 1)
}

/// A piece of the text, and where to read on.
#[derive(Clone, Copy)]
pub(crate) struct Piece {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) next: usize,
}

/// The next item of a list in brackets. At the end of the list, it is empty and `next` is past the bracket.
pub(crate) fn item(text: &[u8], at: usize) -> Option<Piece> {
    let start = blank(text, at);
    let first = *text.get(start)?;
    if first == b']' {
        return Some(Piece { start, end: start, next: start + 1 });
    }
    let (start, end, after) = if first == b'\'' || first == b'"' {
        let after = quoted(text, start)?;
        (start + 1, after - 1, after)
    } else if plain(first) {
        let stop = start + memchr::memchr3(b',', b']', b'\n', &text[start..])?;
        (start, trim(text, start, stop), stop)
    } else {
        return None;
    };
    let after = blank(text, after);
    match *text.get(after)? {
        b',' => Some(Piece { start, end, next: after + 1 }),
        b']' => Some(Piece { start, end, next: after }),
        _ => None,
    }
}

/// The start of the first item of a list that starts at `at` or after spaces.
pub(crate) fn list(text: &[u8], at: usize) -> Option<usize> {
    let at = spaces(text, at);
    if *text.get(at)? == b'[' { Some(at + 1) } else { None }
}

/// The start of the next line, if only spaces are left on this one.
pub(crate) fn line_end(text: &[u8], at: usize) -> Option<usize> {
    let at = spaces(text, at);
    if *text.get(at)? == b'\n' { Some(at + 1) } else { None }
}

/// The one scalar that a line ends with.
pub(crate) fn scalar(text: &[u8], at: usize) -> Option<Piece> {
    let start = spaces(text, at);
    let first = *text.get(start)?;
    if first == b'\'' || first == b'"' {
        let after = quoted(text, start)?;
        return Some(Piece { start: start + 1, end: after - 1, next: line_end(text, after)? });
    }
    if !plain(first) {
        return None;
    }
    let stop = start + memchr::memchr(b'\n', &text[start..])?;
    Some(Piece { start, end: trim(text, start, stop), next: stop + 1 })
}

/// The offset of the colon after the key that starts at `at`.
pub(crate) fn key(text: &[u8], at: usize) -> Option<usize> {
    let mut end = at;
    while end < text.len() && (text[end].is_ascii_lowercase() || text[end] == b'-') {
        end += 1;
    }
    if end > at && *text.get(end)? == b':' && matches!(*text.get(end + 1)?, b' ' | b'\n') { Some(end) } else { None }
}
