//! Python's `repr` for the values in case names and details, so reports and
//! their grouping keys read as they always have; and `shlex.quote`.

use std::ffi::{OsStr, OsString};

/// A value as Python's `repr` writes it.
pub trait Repr {
    fn repr(&self) -> String;
}

impl Repr for bool {
    fn repr(&self) -> String {
        py_bool(*self).to_owned()
    }
}

impl Repr for u64 {
    fn repr(&self) -> String {
        self.to_string()
    }
}

impl Repr for usize {
    fn repr(&self) -> String {
        self.to_string()
    }
}

impl Repr for &str {
    fn repr(&self) -> String {
        py_str(self)
    }
}

impl Repr for String {
    fn repr(&self) -> String {
        py_str(self)
    }
}

impl Repr for OsString {
    fn repr(&self) -> String {
        py_os_str(self)
    }
}

impl<T: Repr> Repr for Option<T> {
    fn repr(&self) -> String {
        self.as_ref().map_or_else(|| "None".to_owned(), Repr::repr)
    }
}

impl<A: Repr, B: Repr> Repr for (A, B) {
    fn repr(&self) -> String {
        format!("({}, {})", self.0.repr(), self.1.repr())
    }
}

impl<T: Repr> Repr for Vec<T> {
    fn repr(&self) -> String {
        py_list(self)
    }
}

/// `True` or `False`.
pub fn py_bool(value: bool) -> &'static str {
    if value { "True" } else { "False" }
}

/// A Python list of `items`.
pub fn py_list<T: Repr>(items: &[T]) -> String {
    format!("[{}]", items.iter().map(Repr::repr).collect::<Vec<_>>().join(", "))
}

/// A Python tuple of `items`, with the one-element trailing comma.
pub fn py_tuple<T: Repr>(items: &[T]) -> String {
    match items {
        [item] => format!("({},)", item.repr()),
        _ => format!("({})", items.iter().map(Repr::repr).collect::<Vec<_>>().join(", ")),
    }
}

fn quote_for(has_single: bool, has_double: bool) -> char {
    if has_single && !has_double { '"' } else { '\'' }
}

fn push_char(out: &mut String, c: char, quote: char) {
    match c {
        '\\' => out.push_str("\\\\"),
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        _ if c == quote => {
            out.push('\\');
            out.push(c);
        }
        _ if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
        _ if c.is_control() && (c as u32) < 0x100 => out.push_str(&format!("\\x{:02x}", c as u32)),
        _ if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
        _ => out.push(c),
    }
}

/// A Python `str` literal.
pub fn py_str(value: &str) -> String {
    let quote = quote_for(value.contains('\''), value.contains('"'));
    let mut out = String::from(quote);
    for c in value.chars() {
        push_char(&mut out, c, quote);
    }
    out.push(quote);
    out
}

/// A native string as Python's `os.fsdecode` then `repr` writes it: each
/// byte that is not UTF-8 is a lone surrogate, `\udcXX`.
pub fn py_os_str(value: &OsStr) -> String {
    let bytes = value.as_encoded_bytes();
    let quote = quote_for(bytes.contains(&b'\''), bytes.contains(&b'"'));
    let mut out = String::from(quote);
    for chunk in bytes.utf8_chunks() {
        for c in chunk.valid().chars() {
            push_char(&mut out, c, quote);
        }
        for byte in chunk.invalid() {
            out.push_str(&format!("\\udc{byte:02x}"));
        }
    }
    out.push(quote);
    out
}

/// A Python `bytes` literal.
pub fn py_bytes(value: &[u8]) -> String {
    let quote = quote_for(value.contains(&b'\''), value.contains(&b'"'));
    let mut out = format!("b{quote}");
    for &byte in value {
        match byte {
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            _ if char::from(byte) == quote => {
                out.push('\\');
                out.push(char::from(byte));
            }
            0x20..0x7f => out.push(char::from(byte)),
            _ => out.push_str(&format!("\\x{byte:02x}")),
        }
    }
    out.push(quote);
    out
}

/// `shlex.quote`: the word unchanged when it is safe, else single-quoted.
pub fn shlex_quote(word: &str) -> String {
    if word.is_empty() {
        return "''".to_owned();
    }
    if word.bytes().all(|b| b.is_ascii_alphanumeric() || b"@%+=:,./_-".contains(&b)) {
        return word.to_owned();
    }
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_quote_as_python_does() {
        assert_eq!(py_str("plain"), "'plain'");
        assert_eq!(py_str("O'Brian"), "\"O'Brian\"");
        assert_eq!(py_str("both ' and \""), "'both \\' and \"'");
        assert_eq!(py_str("tab\there"), "'tab\\there'");
        assert_eq!(py_str("日本語"), "'日本語'");
        assert_eq!(py_os_str(OsStr::new("a")), "'a'");
        assert_eq!(py_bytes(b"0.1.0"), "b'0.1.0'");
        assert_eq!(py_bytes(b"\xff'"), "b\"\\xff'\"");
    }

    #[test]
    fn sequences_follow_python_punctuation() {
        assert_eq!(py_list(&["--threads=1", "--threads=2"]), "['--threads=1', '--threads=2']");
        assert_eq!(py_list::<&str>(&[]), "[]");
        assert_eq!(py_tuple(&["--dll"]), "('--dll',)");
        assert_eq!(py_tuple::<&str>(&[]), "()");
        assert_eq!(py_tuple(&["-r", "-pie"]), "('-r', '-pie')");
    }

    #[test]
    fn shlex_quotes_only_unsafe_words() {
        assert_eq!(shlex_quote("/tmp/a-b_c.o"), "/tmp/a-b_c.o");
        assert_eq!(shlex_quote(""), "''");
        assert_eq!(shlex_quote("it's"), "'it'\"'\"'s'");
    }
}
