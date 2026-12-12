//! Byte-level matching of diagnostics and banners: the Python runner's
//! regular expressions, written out.

use crate::repr::{Repr, py_bool};

/// Whether `needle` occurs in `haystack`.
pub fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    needle.is_empty() || haystack.windows(needle.len()).any(|window| window == needle)
}

/// The end of an ANSI color sequence, `\x1b[` digits and semicolons `m`,
/// starting at `at`.
fn ansi_end(data: &[u8], at: usize) -> Option<usize> {
    if data.get(at..at + 2)? != b"\x1b[" {
        return None;
    }
    let mut end = at + 2;
    while data.get(end).is_some_and(|b| b.is_ascii_digit() || *b == b';') {
        end += 1;
    }
    (data.get(end) == Some(&b'm')).then_some(end + 1)
}

/// Whether `stderr` holds an ANSI color sequence.
pub fn has_ansi(stderr: &[u8]) -> bool {
    (0..stderr.len()).any(|at| ansi_end(stderr, at).is_some())
}

fn strip_ansi(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut at = 0;
    while at < data.len() {
        if let Some(end) = ansi_end(data, at) {
            at = end;
        } else {
            out.push(data[at]);
            at += 1;
        }
    }
    out
}

/// Whether `stderr` reports a Rust panic or a compiler crash.
pub fn has_panic(stderr: &[u8]) -> bool {
    contains(stderr, b"panicked at") || contains(stderr, b"internal compiler error")
}

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Starts of `word` where a regular expression's `\b` matches before it.
fn word_starts<'a>(data: &'a [u8], word: &'a [u8]) -> impl Iterator<Item = usize> + 'a {
    (0..data.len().saturating_sub(word.len() - 1))
        .filter(move |&at| data[at..].starts_with(word) && (at == 0 || !is_word(data[at - 1])))
}

/// A result's outcome: success, warning count and error count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    pub success: bool,
    pub warnings: usize,
    pub errors: usize,
}

impl Repr for Profile {
    fn repr(&self) -> String {
        format!("[{}, {}, {}]", py_bool(self.success), self.warnings, self.errors)
    }
}

/// Count `\bwarning:` and `\berror(\[...\])?:` in colorless `stderr`.
pub fn profile(success: bool, stderr: &[u8]) -> Profile {
    let stderr = strip_ansi(stderr);
    let warnings = word_starts(&stderr, b"warning:").count();
    let errors = word_starts(&stderr, b"error")
        .filter(|&at| {
            let rest = &stderr[at + 5..];
            match rest.first() {
                Some(b':') => true,
                Some(b'[') => rest[1..]
                    .iter()
                    .position(|&b| b == b']')
                    .is_some_and(|close| close > 0 && rest.get(close + 2) == Some(&b':')),
                _ => false,
            }
        })
        .count();
    Profile { success, warnings, errors }
}

/// The version in the first `\bbald-N.N.N...` of a banner.
pub fn version(banner: &[u8]) -> Option<&[u8]> {
    word_starts(banner, b"bald-").find_map(|at| {
        let start = at + 5;
        let mut end = start;
        for _ in 0..2 {
            let digits = banner[end..].iter().take_while(|b| b.is_ascii_digit()).count();
            if digits == 0 || banner.get(end + digits) != Some(&b'.') {
                return None;
            }
            end += digits + 1;
        }
        if !banner.get(end).is_some_and(u8::is_ascii_digit) {
            return None;
        }
        end += 1;
        end += banner[end..].iter().take_while(|b| b.is_ascii_alphanumeric() || b".+-".contains(b)).count();
        Some(&banner[start..end])
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profile_counts_words_after_stripping_color() {
        let stderr =
            b"\x1b[1mwarning:\x1b[0m one\nld: error: two\nerror[E1]: three\nnoerror: no\nerror[]: no\nerror x\n";
        assert_eq!(profile(false, stderr), Profile { success: false, warnings: 1, errors: 2 });
        assert_eq!(profile(true, b"").repr(), "[True, 0, 0]");
        assert!(has_ansi(b"x\x1b[31;1mred"));
        assert!(!has_ansi(b"\x1b[31x"));
    }

    #[test]
    fn version_reads_the_first_banner_word() {
        assert_eq!(version(b"bald-elf 1\nbald-1.2.3-rc.1+g (x)"), Some(&b"1.2.3-rc.1+g"[..]));
        assert_eq!(version(b"xbald-1.2.3"), None);
        assert_eq!(version(b"bald-1.2"), None);
    }
}
