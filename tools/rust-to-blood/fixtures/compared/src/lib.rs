//! `==` and orders that Blood has no derived form of.
#![allow(dead_code)]
use std::cmp::Ordering;
use std::collections::HashMap;

type Five = (u32, u8, u8, u16, u64);
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Row {
    of: Five,
    name: [u8; 2],
}
fn row(last: u64, name: &[u8; 2]) -> Row {
    Row { of: (1, 2, 3, 4, last), name: *name }
}
#[test]
fn five_parts() {
    let (a, b): (Vec<Five>, Vec<Five>) = (vec![(1, 2, 3, 4, 5)], vec![(1, 2, 3, 4, 6)]);
    assert_eq!(a, a.clone());
    assert_ne!(a, b);
    assert!(a < b && a[0] < b[0] && a[0] != b[0]);
    assert_eq!((Some(a[0]), a[0].cmp(&b[0])), (Some((1, 2, 3, 4, 5)), Ordering::Less));
    assert_ne!(Some(a[0]), None);
    assert!(row(5, b"ab") == row(5, b"ab") && row(5, b"ab") != row(5, b"ac"));
    assert!(row(5, b"ab") < row(5, b"ac") && row(6, b"ab") > row(5, b"ac"));
}
#[test]
fn lists_of_lists() {
    let mut names: Vec<&[u8]> = vec![b"b", b"ab", b"", b"\xff", b"a"];
    names.sort_unstable();
    assert_eq!(names, [&b""[..], b"a", b"ab", b"b", b"\xff"]);
    let mut pairs: Vec<(&[u8], u32)> = vec![(b"b", 1), (b"a", 2), (b"a", 1)];
    pairs.sort();
    assert_eq!(pairs, [(&b"a"[..], 1), (b"a", 2), (b"b", 1)]);
    let mut lists = vec![[[2u8, 1], [0, 0]], [[1, 9], [3, 3]], [[1, 9], [3, 2]]];
    lists.sort();
    assert_eq!(lists[0], [[1, 9], [3, 2]]);
    let mut rows = vec![row(2, b"bb"), row(1, b"zz"), row(2, b"ba")];
    rows.sort();
    assert_eq!(rows, [row(1, b"zz"), row(2, b"ba"), row(2, b"bb")]);
    assert_eq!(rows.iter().max(), Some(&row(2, b"bb")));
    let deep: [Vec<&[u8]>; 2] = [vec![b"a", b"b"], vec![b"a"]];
    assert_eq!((deep[0].cmp(&deep[1]), deep[1] < deep[0]), (Ordering::Greater, true));
}

trait Shape {
    fn size(self) -> u32;
    fn both(self) -> u32;
}
impl Shape for u32 {
    fn size(self) -> u32 {
        self + 1
    }
    fn both(self) -> u32 {
        twice(self)
    }
}
fn twice<T: Shape>(of: T) -> u32 {
    of.size() * 2
}
/// A trait's method has no body, and may lead back here.
fn counts<T: Shape>(of: T, mut each: impl FnMut(u32)) {
    each(of.size());
}
#[test]
fn methods_without_bodies() {
    let mut sum = 5u32.both();
    counts(3u32, |n| sum += n);
    assert_eq!(sum, 16);
}
/// Blood has no hash for five parts, so the key is a struct.
fn by_five(map: &HashMap<Five, u32>, key: Five) -> Option<u32> {
    map.get(&key).copied()
}
#[test]
fn hashed_five() {
    let map = HashMap::from([((1, 2, 3, 4, 5), 6)]);
    assert_eq!((by_five(&map, (1, 2, 3, 4, 5)), by_five(&map, (1, 2, 3, 4, 6))), (Some(6), None));
}

#[derive(Debug, PartialEq)]
enum Found<'a> {
    Known,
    Other(&'a str),
}
fn known() -> [&'static str; 2] {
    ["one", "two"]
}
fn found(text: &str) -> Found<'_> {
    if known().contains(&text) {
        return Found::Known;
    }
    Found::Other(text)
}
fn tail(text: &str) -> Option<Vec<u8>> {
    text.strip_prefix("tail-").map(|rest| rest.as_bytes().to_vec())
}
#[test]
fn lent_for_a_while() {
    assert_eq!((found("two"), found("three")), (Found::Known, Found::Other("three")));
    assert!([3u8, 4].contains(&4) && vec![String::from("a")].contains(&"a".to_owned()));
    assert_eq!(tail("tail-x").as_deref(), Some(&b"x"[..]));
    assert_eq!(tail("x").as_deref().map_or(0, <[u8]>::len), 0);
    assert_eq!(tail("tail-abc").as_ref().map(|t| t.len()), Some(3));
}

/// Only `eq` is written for texts, so `ne` is the one of the trait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Tag([u8; 2]);
impl PartialEq<str> for Tag {
    fn eq(&self, other: &str) -> bool {
        self.0 == other.as_bytes()
    }
}
impl PartialEq<Tag> for str {
    fn eq(&self, other: &Tag) -> bool {
        other == self
    }
}
#[test]
fn a_type_and_a_text() {
    let (ab, texts) = (Tag(*b"ab"), ["ab", "ac", "abc", ""]);
    assert!(texts.map(|t| ab == *t) == [true, false, false, false]);
    assert!(texts.map(|t| ab != *t) == [false, true, true, true]);
    assert!(texts.map(|t| *t != ab) == [false, true, true, true]);
    assert!(ab != Tag(*b"ac"));
}

/// A derived comparison beside others, which refer to each other.
#[derive(Clone, PartialEq, Eq)]
pub struct Label(Vec<u8>);

impl PartialEq<str> for Label {
    fn eq(&self, other: &str) -> bool {
        self.0[1..] == *other.as_bytes()
    }
}

impl PartialEq<&str> for Label {
    fn eq(&self, other: &&str) -> bool {
        self == *other
    }
}

impl PartialEq<String> for Label {
    fn eq(&self, other: &String) -> bool {
        self == other.as_str()
    }
}

fn keep(word: &str, words: &mut Vec<String>) {
    words.push(word.into());
    words.push(String::from(word));
}

#[test]
fn with_other_types() {
    let label = Label(b"~a".to_vec());
    assert!(label == *"a" && label == "a" && label == "a".to_owned());
    assert!(label != *"~a" && label == label.clone() && label != Label(b"a".to_vec()));
    let mut words = Vec::new();
    keep("ab", &mut words);
    assert_eq!(words, ["ab", "ab"]);
}

fn route<'a>(a: &'a str, b: &'a str) -> (&'a str, &'a str) {
    if a == "x" { (b, a) } else { (a, b) }
}

/// A pair made of texts that are owned, against one of lent texts.
pub fn has_pair(names: &[(String, String)], a: &str, b: &str) -> bool {
    let wanted = route(a, b);
    names.iter().any(|n| (n.0.as_str(), n.1.as_str()) == wanted)
}

#[test]
fn pairs_of_texts() {
    let names = [("a".to_owned(), "x".to_owned())];
    assert_eq!((has_pair(&names, "x", "a"), has_pair(&names, "x", "b")), (true, false));
}
