#![forbid(unsafe_code)]
//! The `[...]` classes of symbol-name patterns, as glibc's `fnmatch` reads them.

/// What a class at the start of a pattern makes of one character.
pub enum ClassMatch {
    /// Whether it matches, and the length of the class.
    Set(bool, usize),
    /// Nothing closes it: its bracket stands for itself.
    Unclosed,
    /// No character matches.
    Never,
}
/// GNU ld leaves classes to glibc's `fnmatch`, which decides what a broken one
/// means when it comes to the break: a character of a member before the break
/// has matched by then.
pub fn match_class(pat: &[u8], c: u8) -> ClassMatch {
    debug_assert_eq!(pat[0], b'[');
    let mut i = 1;
    let negate = pat.get(i) == Some(&b'!') || pat.get(i) == Some(&b'^');
    if negate {
        i += 1;
    }
    let mut matched = false;
    let start = i;
    while i < pat.len() && (pat[i] != b']' || i == start) {
        let class = pat[i..].strip_prefix(b"[:").and_then(|rest| {
            // No class has a `z` in its name, and glibc takes none for a name.
            let end = rest.iter().take_while(|b| matches!(b, b'a'..=b'y')).count();
            rest[end..].starts_with(b":]").then(|| &rest[..end])
        });
        if let Some(class) = class {
            matched |= match class {
                b"alnum" => c.is_ascii_alphanumeric(),
                b"alpha" => c.is_ascii_alphabetic(),
                b"blank" => matches!(c, b' ' | b'\t'),
                b"cntrl" => c.is_ascii_control(),
                b"digit" => c.is_ascii_digit(),
                b"graph" => c.is_ascii_graphic(),
                b"lower" => c.is_ascii_lowercase(),
                b"print" => c.is_ascii_graphic() || c == b' ',
                b"punct" => c.is_ascii_punctuation(),
                b"space" => c.is_ascii_whitespace() || c == 0x0b,
                b"upper" => c.is_ascii_uppercase(),
                b"xdigit" => c.is_ascii_hexdigit(),
                _ if matched => false,
                _ => return ClassMatch::Set(false, pat.len()),
            };
            i += class.len() + 4;
            continue;
        }
        i += match class_member(&pat[i..]) {
            ClassMember::Range(first, last, len) => {
                matched |= first <= c && c <= last;
                len
            }
            ClassMember::Open(first) if matched || first == c => return ClassMatch::Unclosed,
            ClassMember::Broken(at) if matched => match collating_symbol(&pat[i + at..]) {
                Some(len) => at + len,
                None => return ClassMatch::Never,
            },
            ClassMember::Open(_) | ClassMember::Broken(_) => return ClassMatch::Never,
        };
    }
    if i >= pat.len() {
        return ClassMatch::Unclosed;
    }
    ClassMatch::Set(matched ^ negate, i + 1)
}

/// Length of a valid bracket expression, including POSIX named classes.
/// Script scanners use this to keep punctuation inside a class in its token.
pub fn character_class_len(pattern: &[u8]) -> Option<usize> {
    if pattern.first() != Some(&b'[') {
        return None;
    }
    match match_class(pattern, 0) {
        ClassMatch::Set(_, len) => Some(len),
        ClassMatch::Unclosed | ClassMatch::Never => None,
    }
}

/// Whether a `]` without a backslash of its own follows, as every valid bracket expression has.
pub fn may_close_class(text: &[u8]) -> bool {
    let mut escaped = false;
    text.iter().any(|&b| {
        let closes = b == b']' && !escaped;
        escaped = b == b'\\' && !escaped;
        closes
    })
}

/// What the text of a set starts with, other than a named class.
pub enum ClassMember {
    /// The characters from the first to the last, in so many bytes of text.
    Range(u8, u8, usize),
    /// A range from this character whose end the text does not reach.
    Open(u8),
    /// The text from this place on is an escape of nothing, or a collating
    /// symbol other than one byte.
    Broken(usize),
}

pub fn class_member(pat: &[u8]) -> ClassMember {
    if let [b'[', b'=', only, b'=', b']', ..] = *pat {
        // No range starts with an equivalence class.
        return ClassMember::Range(only, only, 5);
    }
    let Some((first, len)) = class_byte(pat) else {
        return ClassMember::Broken(0);
    };
    if pat.get(len) != Some(&b'-') || pat.get(len + 1) == Some(&b']') {
        return ClassMember::Range(first, first, len);
    }
    if len + 1 == pat.len() {
        return ClassMember::Open(first);
    }
    match class_byte(&pat[len + 1..]) {
        Some((last, more)) => ClassMember::Range(first, last, len + 1 + more),
        None => ClassMember::Broken(len + 1),
    }
}

/// One end of a range, and the length it is written in.
fn class_byte(pat: &[u8]) -> Option<(u8, usize)> {
    match *pat {
        [b'[', b'.', only, b'.', b']', ..] => Some((only, 5)),
        [b'[', b'.', ..] | [b'\\'] | [] => None,
        [b'\\', byte, ..] => Some((byte, 2)),
        [byte, ..] => Some((byte, 1)),
    }
}

/// The length of the collating symbol at the start, of any name.
pub fn collating_symbol(pat: &[u8]) -> Option<usize> {
    let name = pat.strip_prefix(b"[.")?;
    name.windows(2).position(|end| end == b".]").map(|len| len + 4)
}
