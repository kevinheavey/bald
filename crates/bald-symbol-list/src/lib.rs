#![forbid(unsafe_code)]
//! The names a file lists, one a line (`--symbol-ordering-file`).
//!
//! An order file for a large program names 100,000 symbols and more. The list
//! keeps the file's bytes and where each name lies in them, and its clones
//! share both: a vector per name took 30 ms to fill, clone with the parsed
//! arguments and free for Clang's 145,000 functions.
use std::ops::Range;
use std::sync::Arc;

#[derive(Clone, Debug, Default)]
pub struct SymbolList {
    /// The file's name, for messages about it.
    file: Arc<str>,
    text: Arc<Vec<u8>>,
    /// Each name's start and end in `text`.
    names: Arc<Vec<(u32, u32)>>,
}

impl SymbolList {
    /// The names in the `text` of `file`: `name_of` says where in a line its name lies, an
    /// empty range for none. `None` if `text` exceeds 4 GiB.
    pub fn from_lines(file: &str, text: Vec<u8>, name_of: impl Fn(&[u8]) -> Range<usize>) -> Option<Self> {
        u32::try_from(text.len()).ok()?;
        let mut names = Vec::new();
        let mut start = 0;
        for end in memchr::memchr_iter(b'\n', &text).chain([text.len()]) {
            let name = name_of(&text[start..end]);
            if !name.is_empty() {
                names.push(((start + name.start) as u32, (start + name.end) as u32));
            }
            start = end + 1;
        }
        Some(Self { file: file.into(), text: Arc::new(text), names: Arc::new(names) })
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[u8]> + DoubleEndedIterator {
        self.names.iter().map(|&(start, end)| &self.text[start as usize..end as usize])
    }

    pub fn file(&self) -> &str {
        &self.file
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::SymbolList;

    #[test]
    fn names_keep_their_bytes_and_order() {
        let name_of = |line: &[u8]| {
            let start = line.iter().position(|byte| !byte.is_ascii_whitespace()).unwrap_or(line.len());
            if line.starts_with(b"#") { 0..0 } else { start..start + line.trim_ascii().len() }
        };
        let list = SymbolList::from_lines("order", b"  b \n\n# no\na c\r\n\xff\nlast".to_vec(), name_of).unwrap();
        let expected: [&[u8]; 4] = [b"b", b"a c", b"\xff", b"last"];
        assert!(list.iter().eq(expected));
        assert_eq!((list.len(), list.is_empty()), (4, false));
        assert!(list.clone().iter().rev().eq(expected.into_iter().rev()));
        assert!(SymbolList::from_lines("order", Vec::new(), name_of).unwrap().is_empty());
        assert!(SymbolList::default().iter().next().is_none());
    }
}
