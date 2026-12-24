#![forbid(unsafe_code)]
//! The tokenizer for GNU ld version scripts and dynamic lists.
pub mod export_list;
pub mod implicit;

use bald_symbol_pattern::text::{Segment, Text};
use bstr::BString;
use std::sync::Arc;
#[derive(Debug, PartialEq)]
pub enum Tok {
    LBrace,
    RBrace,
    Semi,
    Colon,
    Word(Text),
    /// A double-quoted symbol expression: GNU treats wildcard bytes inside it
    /// literally rather than passing them to fnmatch.
    Literal(BString),
}
const SPECIAL: [bool; 256] = {
    let mut table = [false; 256];
    let bytes = b" \t\r\n\x0b\x0c{};#:/[()<>,=+&|%~";
    let mut i = 0;
    while i < bytes.len() {
        table[bytes[i] as usize] = true;
        i += 1;
    }
    let mut high = 128;
    while high < 256 {
        table[high] = true;
        high += 1;
    }
    table
};
// Match LLD's unquoted word bytes. A double colon is handled at the run
// boundary since a single colon belongs to the version-script grammar.
const LLD_PATTERN_SPECIAL: [bool; 256] = {
    let mut table = [true; 256];
    let mut at = 0;
    while at < 128 {
        let byte = at as u8;
        table[at] = !(byte.is_ascii_alphanumeric()
            || matches!(
                byte,
                b'_' | b'.' | b'$' | b'/' | b'\\' | b'~' | b'=' | b'+' | b'[' | b']' | b'*' | b'?' | b'-' | b'!' | b'^'
            ));
        at += 1;
    }
    table
};
const TAG_SPECIAL: [bool; 256] = {
    let mut table = [true; 256];
    let mut i = 0;
    while i < 128 {
        let byte = i as u8;
        if byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'.') {
            table[i] = false;
        }
        i += 1;
    }
    table
};
const IMPLICIT_SPECIAL: [bool; 256] = {
    let mut table = [true; 256];
    let mut at = 0;
    while at < table.len() {
        table[at] = implicit::WORD[at] & 8 == 0;
        at += 1;
    }
    table
};
/// GNU's pattern state also ends a word at a byte that cannot continue one.
const GNU_PATTERN_SPECIAL: [bool; 256] = {
    let mut table = SPECIAL;
    let mut at = 0;
    while at < table.len() {
        table[at] |= implicit::WORD[at] == 0;
        at += 1;
    }
    table
};
/// The end of a run of bytes the word loop below only steps over.
#[inline]
fn plain_run_end(b: &[u8], start: usize, stop: &[bool; 256]) -> usize {
    b[start..].iter().position(|&byte| stop[byte as usize]).map_or(b.len(), |run| start + run)
}
pub fn tokenize_for(text: &str, lld: bool) -> Result<Vec<Tok>, &'static str> {
    tokenize_bytes_for(text.as_bytes(), lld)
}
/// A GNU positional VERSION body, checked before input-file expansion.
#[derive(Debug)]
pub struct ImplicitVersion {
    text: Vec<u8>,
    tokens: Vec<Tok>,
}
impl ImplicitVersion {
    pub fn gnu(text: Vec<u8>) -> Result<Self, &'static str> {
        let tokens = tokenize_gnu_implicit(&text)?;
        Ok(Self { text, tokens })
    }
    pub fn text(&self) -> &[u8] {
        &self.text
    }
    /// A cached GNU scan is only valid for the dialect that produced it.
    pub fn into_parts_for(self, lld: bool) -> Result<(Vec<u8>, Vec<Tok>), &'static str> {
        let tokens = if lld { tokenize_bytes_for(&self.text, true)? } else { self.tokens };
        Ok((self.text, tokens))
    }
}

/// Reuse the ordinary token scan for the common unquoted GNU grammar. Quoted
/// strings and character classes have distinct token/byte boundaries; retain
/// the complete lexical validator for those less common bodies.
pub fn tokenize_gnu_implicit(b: &[u8]) -> Result<Vec<Tok>, &'static str> {
    if b.contains(&b'"') || b.contains(&b'[') {
        if !implicit::valid_gnu_version_bytes(b) {
            return Err("invalid byte in assumed GNU version script");
        }
        return tokenize_bytes_for(b, false);
    }
    tokenize_inner::<true, false>(b, false, None, &mut Place::default())
}

pub fn tokenize_bytes_for(b: &[u8], lld: bool) -> Result<Vec<Tok>, &'static str> {
    if let Some(tokens) = tokenize_lines_in_parallel(b, lld, None) {
        return tokens;
    }
    tokenize_inner::<false, false>(b, lld, None, &mut Place::default())
}

/// [`tokenize_bytes_for`] with parallel runs that keep their words in the mapping.
pub fn tokenize_shared(script: &Segment, lld: bool) -> Result<Vec<Tok>, &'static str> {
    let b = script.bytes();
    if let Some(tokens) = tokenize_lines_in_parallel(b, lld, Some(script)) {
        return tokens;
    }
    tokenize_inner::<false, false>(b, lld, None, &mut Place::default())
}

/// A large LLD script with no quotes, comments or bracket classes has no
/// token across a line break, so its lines tokenize in independent runs (a
/// rustc dylib's lists tens of thousands of names). Runs are joined in order,
/// and the first run's error is the one the whole scan would report first.
fn tokenize_lines_in_parallel(b: &[u8], lld: bool, script: Option<&Segment>) -> Option<Result<Vec<Tok>, &'static str>> {
    const RUN: usize = 256 << 10;
    if !lld || b.len() < 4 * RUN {
        return None;
    }
    let threads = bald_execution::parallelism().min(16).min(b.len() / RUN);
    if threads < 2 {
        return None;
    }
    // Cut after a line break near each even share of the bytes.
    let mut cuts = vec![0];
    for part in 1..threads {
        let at = b.len() * part / threads;
        let cut = memchr::memchr(b'\n', &b[at..]).map_or(b.len(), |line| at + line + 1);
        if cut > *cuts.last()? && cut < b.len() {
            cuts.push(cut);
        }
    }
    cuts.push(b.len());
    let runs: Vec<(usize, &[u8])> = cuts.windows(2).map(|pair| (pair[0], &b[pair[0]..pair[1]])).collect();
    // Each run first checks its own bytes for what could carry a token
    // across a line break; a line cut cannot split a `/*`. Any such byte
    // sends the whole script to the serial scan.
    let independent =
        |run: &[u8]| memchr::memchr3(b'"', b'#', b'[', run).is_none() && memchr::memmem::find(run, b"/*").is_none();
    let scan = move |(at, run): (usize, &[u8])| {
        independent(run).then(|| {
            let segment = script.map(|script| Arc::new(script.clone()));
            let shared = segment.as_ref().map(|segment| (segment, at));
            tokenize_inner::<false, false>(run, true, shared, &mut Place::default())
        })
    };
    let scanned: Vec<Option<Result<Vec<Tok>, &'static str>>> = std::thread::scope(|scope| {
        let others: Vec<_> =
            runs[1..].iter().map(|&run| bald_execution::threads::spawn_scoped(scope, move || scan(run))).collect();
        let first = scan(runs[0]);
        std::iter::once(first)
            .chain(others.into_iter().map(|thread| thread.join().unwrap_or(Some(Err("version script scan failed")))))
            .collect()
    });
    if scanned.iter().any(Option::is_none) {
        return None;
    }
    let mut tokens = Vec::with_capacity(scanned.iter().flatten().map(|run| run.as_ref().map_or(0, Vec::len)).sum());
    for run in scanned.into_iter().flatten() {
        match run {
            Ok(run) => tokens.extend(run),
            Err(error) => return Some(Err(error)),
        }
    }
    Some(Ok(tokens))
}

/// The line of token `token` of a script that failed to parse, or the line
/// where its scan fails or ends before that token. Scans the script again.
#[cold]
pub fn token_line(b: &[u8], lld: bool, token: usize) -> usize {
    let mut place = Place { token, start: 0 };
    let scanned = tokenize_inner::<false, true>(b, lld, None, &mut place);
    let end = match scanned {
        // Past the last token: the end of the text itself.
        Ok(tokens) if tokens.len() <= token => b.trim_ascii_end().len(),
        Ok(_) | Err(_) => place.start,
    };
    1 + memchr::memchr_iter(b'\n', &b[..end]).count()
}

/// Where a `LOCATE` scan found token number `token`.
#[derive(Default)]
struct Place {
    token: usize,
    start: usize,
}

/// Tokenize `b`; with `shared`, words are spans of the segment, `b`
/// starting at the given offset in it.
fn tokenize_inner<const IMPLICIT: bool, const LOCATE: bool>(
    b: &[u8],
    lld: bool,
    shared: Option<(&Arc<Segment>, usize)>,
    place: &mut Place,
) -> Result<Vec<Tok>, &'static str> {
    let mut toks = Vec::new();
    let mut i = 0;
    let mut depth = 0usize;
    // No bracket expression closes from here on.
    let mut unclosed = b.len();
    let tag_byte = |c: u8| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.' | b'$');
    while i < b.len() {
        if LOCATE {
            if toks.len() > place.token {
                break;
            }
            place.start = i;
        }
        match b[i] {
            byte if !byte.is_ascii() => {
                if IMPLICIT {
                    return Err("invalid byte in assumed GNU version script");
                }
                if lld {
                    return Err("invalid byte in unquoted version-script word; use quotes");
                }
                i += 1;
            }
            byte if !lld
                && depth == 0
                && (!tag_byte(byte) || byte.is_ascii_digit())
                && !matches!(byte, b'{' | b'}' | b';' | b'#' | b',')
                && byte != b':'
                && !(byte == b'/' && b.get(i + 1) == Some(&b'*'))
                && !byte.is_ascii_whitespace() =>
            {
                if IMPLICIT {
                    return Err("invalid byte in assumed GNU version script");
                }
                i += 1;
            }
            b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c => {
                if IMPLICIT && matches!(b[i], 0x0b | 0x0c) {
                    return Err("invalid byte in assumed GNU version script");
                }
                i += 1;
            }
            b'#' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                if i + 1 >= b.len() {
                    return Err("unterminated comment in version script");
                }
                i += 2;
            }
            byte if !lld
                && implicit::WORD[byte as usize] == 0
                && !matches!(byte, b'{' | b'}' | b';' | b':' | b',' | b'"') =>
            {
                if IMPLICIT {
                    return Err("invalid byte in assumed GNU version script");
                }
                if !LOCATE {
                    eprintln!("warning: ignoring invalid character in version script: {}", char::from(byte));
                }
                i += 1;
            }
            b'=' | b'+' | b'~' if !lld => {
                return Err("invalid punctuation in unquoted version-script word");
            }
            b'(' | b')' | b'<' | b'>' | b',' | b'&' | b'|' | b'%' => {
                return Err("invalid punctuation in unquoted version-script word");
            }
            b'{' => {
                toks.push(Tok::LBrace);
                depth += 1;
                i += 1;
            }
            b'}' => {
                toks.push(Tok::RBrace);
                depth = depth.saturating_sub(1);
                i += 1;
            }
            b';' => {
                toks.push(Tok::Semi);
                i += 1;
            }
            b':' if b.get(i + 1) != Some(&b':') => {
                toks.push(Tok::Colon);
                i += 1;
            }
            b'"' => {
                i += 1;
                // Bytes, not chars: a UTF-8 name must keep its encoding.
                let start = i;
                while i < b.len() && b[i] != b'"' {
                    i += 1;
                }
                let word = BString::from(&b[start..i]);
                if i < b.len() {
                    i += 1;
                }
                toks.push(Tok::Literal(word));
            }
            _ => {
                let start = i;
                let tag = !lld && depth == 0;
                if IMPLICIT && b[i].is_ascii_digit() {
                    return Err("invalid byte in assumed GNU version script");
                }
                // GNU's V_IDENTIFIER starts with neither a digit (skipped as
                // an invalid character) nor `::` (two `:` tokens).
                if !lld && !tag && b[i].is_ascii_digit() {
                    if !LOCATE {
                        eprintln!("warning: ignoring invalid character in version script: {}", char::from(b[i]));
                    }
                    i += 1;
                    continue;
                }
                if !lld && !tag && b[i..].starts_with(b"::") {
                    toks.extend([Tok::Colon, Tok::Colon]);
                    i += 2;
                    continue;
                }
                // V_TAG admits '$' only as its first character. Patterns
                // inside a node continue through the ordinary fast path.
                if tag || IMPLICIT && !IMPLICIT_SPECIAL[b[i] as usize] {
                    i += 1;
                }
                let mut scan_classes = true;
                let special = if tag {
                    &TAG_SPECIAL
                } else if IMPLICIT {
                    &IMPLICIT_SPECIAL
                } else {
                    &SPECIAL
                };
                // Bytes that pass both of the loop's first two checks.
                let plain = if lld {
                    &LLD_PATTERN_SPECIAL
                } else if tag || IMPLICIT {
                    special
                } else {
                    &GNU_PATTERN_SPECIAL
                };
                while i < b.len() {
                    i = plain_run_end(b, i, plain);
                    if i == b.len() {
                        break;
                    }
                    if lld {
                        if b[i..].starts_with(b"::") {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    if !tag && implicit::WORD[b[i] as usize] == 0 && b[i] != b':' {
                        break;
                    }
                    if !special[b[i] as usize] {
                        i += 1;
                        continue;
                    }
                    if !b[i].is_ascii() || (tag && (b[i] == b'$' || !tag_byte(b[i]))) {
                        break;
                    }
                    if !IMPLICIT && b[i] == b'[' && scan_classes && i < unclosed {
                        let len = bald_symbol_pattern::character_class_len(&b[i..]);
                        if len.is_none() && !bald_symbol_pattern::may_close_class(&b[i..]) {
                            unclosed = i;
                        }
                        let len = len.filter(|&len| gnu_colons(&b[i..i + len]));
                        if let Some(len) = len.filter(|&len| b[i..i + len].is_ascii()) {
                            i += len;
                            continue;
                        }
                        // No repeated scans of an unmatched bracket's suffix.
                        scan_classes = false;
                    }
                    if matches!(b[i], b'(' | b')' | b'<' | b'>' | b',' | b'=' | b'+' | b'&' | b'|' | b'%' | b'~') {
                        break;
                    }
                    if matches!(b[i], b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c | b'{' | b'}' | b';' | b'#') {
                        break;
                    }
                    if b[i..].starts_with(b"/*") {
                        break;
                    }
                    if b[i] == b':' {
                        // `global:` is grammar; `namespace::name` is one C++
                        // pattern token. Consume a double colon as content.
                        if b.get(i + 1) == Some(&b':') {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    if IMPLICIT {
                        return Err("invalid byte in assumed GNU version script");
                    }
                    i += 1;
                }
                if i == start {
                    return Err("invalid byte in unquoted version-script word; use quotes");
                }
                toks.push(Tok::Word(match shared {
                    Some((segment, at)) => Text::shared(segment, at + start, i - start),
                    None => Text::from(&b[start..i]),
                }));
            }
        }
    }
    Ok(toks)
}

fn gnu_colons(bytes: &[u8]) -> bool {
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == b':' {
            if bytes.get(at + 1) != Some(&b':') {
                return false;
            }
            at += 1;
        }
        at += 1;
    }
    true
}
