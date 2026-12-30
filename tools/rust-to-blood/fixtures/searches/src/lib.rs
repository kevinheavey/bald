//! `memchr::memmem`: one search, all places, and a finder that is kept.
use memchr::memmem::{self, Finder};

#[derive(Clone)]
pub struct Pieces {
    pieces: Vec<Finder<'static>>,
}

impl Pieces {
    fn new(text: &str) -> Pieces {
        Pieces {
            pieces: text
                .as_bytes()
                .split(|&b| b == b'*')
                .filter(|p| !p.is_empty())
                .map(|p| Finder::new(p).into_owned())
                .collect(),
        }
    }

    fn matches(&self, mut rest: &[u8]) -> bool {
        for piece in &self.pieces {
            let Some(at) = piece.find(rest) else { return false };
            rest = &rest[at + piece.needle().len()..];
        }
        true
    }

    fn first(&self) -> Option<&[u8]> {
        self.pieces.first().map(|piece| piece.needle()).filter(|first| first.len() >= 2)
    }
}

fn comments(text: &[u8]) -> Vec<(usize, usize)> {
    let mut found = Vec::new();
    let mut at = 0;
    while let Some(start) = memmem::find(&text[at..], b"/*").map(|start| at + start) {
        let end = memmem::find(&text[start..], b"*/").map_or(text.len(), |end| start + end + 2);
        found.push((start, end));
        at = end;
    }
    found
}

fn places(text: &[u8], name: &[u8]) -> Vec<usize> {
    memmem::find_iter(text, name).collect()
}

fn whole_words(text: &[u8], name: &str) -> usize {
    let mut found = memmem::find_iter(text, name.as_bytes());
    let mut n = 0;
    while let Some(at) = found.next() {
        n += usize::from(at == 0 || text[at - 1] == b' ');
    }
    n
}

fn none_of(text: &[u8]) -> bool {
    let finders = [b"-stack".as_slice(), b"-heap"].map(Finder::new);
    finders.iter().all(|finder| finder.find(text).is_none())
}

#[test]
fn one_place() {
    assert_eq!(memmem::find(b"xabcab", b"ab"), Some(1));
    assert_eq!(memmem::find(b"xabcab", b"b"), Some(2));
    assert_eq!(memmem::find(b"xabca", b"cab"), None);
    assert_eq!(memmem::find(b"ab", b"abc"), None);
    assert_eq!(memmem::find(b"ab", b""), Some(0));
    assert_eq!(memmem::find(b"", b""), Some(0));
    assert_eq!(memmem::find(b"", b"a"), None);
    assert_eq!(memmem::rfind(b"xabcab", b"ab"), Some(4));
    assert_eq!(memmem::rfind(b"xabcab", b"d"), None);
    assert_eq!(memmem::rfind(b"xab", b""), Some(3));
    assert!(memmem::find(b"names\0.gnu.lto_", b".gnu.lto_").is_some());
}

#[test]
fn all_places() {
    assert_eq!(places(b"aaaaa", b"aa"), [0, 2]);
    assert_eq!(places(b"abcabc", b"abc"), [0, 3]);
    assert_eq!(places(b"abc", b""), [0, 1, 2, 3]);
    assert_eq!(places(b"", b"a"), []);
    assert_eq!(whole_words(b"one two one-one", "one"), 2);
    assert_eq!(comments(b"a /* b */ c /* d"), [(2, 9), (12, 16)]);
}

#[test]
fn finders() {
    let glob = Pieces::new("*ab*cd*");
    assert!(glob.matches(b"xabycdz"));
    assert!(!glob.clone().matches(b"cdab"));
    assert!(!glob.matches(b"abd"));
    assert_eq!(glob.first(), Some(&b"ab"[..]));
    assert_eq!(Pieces::new("a*").first(), None);
    assert!(none_of(b"-hea -stac") && !none_of(b"x -heap"));
    let marker = Finder::new(b"\0\0\xff\xff");
    assert_eq!(marker.find(b"a\0\0\xff\xff"), Some(1));
    assert_eq!(Finder::new("text").find(b"a text"), Some(2));
}
