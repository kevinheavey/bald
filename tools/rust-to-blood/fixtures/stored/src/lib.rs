//! Views that are kept, lent and given back where Blood's checker wants other words than Rust's.
use std::borrow::Cow;
use std::collections::HashMap;

const NAMES: [&str; 3] = ["zero", "one", "two"];

fn each(n: u32, mut f: impl FnMut(u32)) {
    for i in 0..n {
        f(i);
    }
}

/// The result is no view of the argument.
fn name(n: (u32, u32)) -> &'static str {
    if n.0 == 0 { "none" } else { "some" }
}

fn option(n: u32) -> &'static [u8] {
    match n {
        0 => b"include",
        1 => b"export",
        _ => b"",
    }
}

fn by_name<'a>(items: &[(u32, u32)], name: impl Fn((u32, u32)) -> &'a str) -> Vec<&'a str> {
    let mut found = Vec::new();
    for &item in items {
        found.push(name(item));
    }
    found
}

#[derive(Default, Clone, Copy)]
struct Policy<'a> {
    bytes: &'a [u8],
    lists: &'a [&'a [u8]],
}

struct History<'a> {
    first: &'a str,
    reads: Option<Vec<u32>>,
}

impl<'a> History<'a> {
    fn record(&mut self, n: u32) {
        self.reads.as_mut().unwrap().push(n);
    }
}

struct Section {
    name: Vec<u8>,
}

impl Section {
    fn kind(&self) -> u32 {
        match self.name.as_slice() {
            b".note.gnu" => 1,
            name if name.starts_with(b".note") => 2,
            _ => 3,
        }
    }
}

enum Bound {
    File,
    Data,
    At(u32),
}

fn bound(b: Bound, ends: Option<(u32, u32)>) -> u32 {
    match b {
        Bound::File | Bound::Data if let Some((data, _)) = ends => data,
        Bound::At(at) => at,
        _ => 0,
    }
}

struct Patch([u8; 5]);

impl Patch {
    fn bytes(&self) -> &[u8; 5] {
        &self.0
    }
}

fn keep<'a>(kept: &mut Vec<&'a [u8]>, part: &'a [u8]) {
    kept.push(part);
}

fn rest(text: &str) -> (u32, &str) {
    let body = text.trim_start_matches([' ', '\t']);
    (1, &body[1..])
}

#[test]
fn views_in_a_table() {
    let names = ["a".to_owned(), "b".to_owned()];
    let mut texts: HashMap<&str, &str> = HashMap::new();
    assert_eq!(texts.insert(&names[0], "x"), None);
    assert_eq!(texts.insert(&names[0], &names[1]), Some("x"));
    let mut lists: HashMap<&str, &[u8]> = HashMap::new();
    lists.insert(&names[0], b"x");
    assert!(lists.insert(&names[0], &names[1].as_bytes()[..1]).is_some());
    assert!(lists.insert("q", b"r").is_none());
    assert_eq!((texts["a"], lists["a"], lists["q"]), ("b", &b"b"[..], &b"r"[..]));
}

#[test]
fn old_view() {
    let mut table: HashMap<&str, &[u8]> = HashMap::new();
    let old = table.insert("a", b"b");
    assert_eq!(old, None);
}

#[test]
fn put_back_in_a_closure() {
    let mut seen: HashMap<&str, u32> = HashMap::new();
    ["a", "b", "a"].iter().for_each(|&word| *seen.entry(word).or_default() += 1);
    each(3, |_| *seen.entry("c").or_default() += 2);
    assert_eq!((seen["a"], seen["b"], seen["c"]), (2, 1, 6));
}

#[test]
fn for_ever() {
    let pairs = [(0, 1), (1, 2)];
    let mut names = Vec::new();
    for pair in pairs {
        names.push(name(pair));
    }
    assert_eq!(names, ["none", "some"]);
    assert_eq!((option(0), option(1), option(2)), (&b"include"[..], &b"export"[..], &b""[..]));
    assert_eq!(by_name(&pairs, |pair| NAMES[pair.1 as usize]), ["one", "two"]);
}

#[test]
fn empty_lists() {
    let policy = Policy::default();
    assert_eq!((policy.bytes.len(), policy.lists.len()), (0, 0));
}

#[test]
fn taken_beside_a_view() {
    let mut history = History { first: "x", reads: Some(vec![1]) };
    history.record(2);
    assert_eq!((history.first, history.reads), ("x", Some(vec![1, 2])));
}

#[test]
#[should_panic(expected = "called `Option::unwrap()` on a `None` value")]
fn nothing_beside_a_view() {
    History { first: "x", reads: None }.record(2);
}

#[test]
fn guards() {
    let kind = |name: &[u8]| Section { name: name.to_vec() }.kind();
    assert_eq!((kind(b".note.gnu"), kind(b".note.x"), kind(b".text")), (1, 2, 3));
    let ends = Some((7, 8));
    assert_eq!((bound(Bound::File, ends), bound(Bound::Data, ends), bound(Bound::Data, None)), (7, 7, 0));
    assert_eq!(bound(Bound::At(4), ends), 4);
}

#[test]
fn joined_lists() {
    let header = [1u8, 2];
    assert_eq!([header; 3].concat(), [1, 2, 1, 2, 1, 2]);
    let more: &[u8] = &header[1..];
    assert_eq!([&[9], more, b"z"].concat(), [9, 2, b'z']);
}

#[test]
fn kept_parts() {
    let bytes = [1u8, 2, 3];
    let mut kept = Vec::new();
    keep(&mut kept, &bytes[..1]);
    keep(&mut kept, &bytes[1..]);
    assert_eq!(kept, [&[1][..], &[2, 3]]);
    assert_eq!(rest(" \t0x"), (1, "x"));
    assert_eq!(Patch([0; 5]).bytes().len(), 5);
}

#[test]
fn turned_array() {
    let lists = [vec![1], vec![2, 3]];
    let turned: Vec<u32> = lists.into_iter().rev().flatten().collect();
    assert_eq!(turned, [2, 3, 1]);
}

#[test]
fn wide_numbers() {
    let shown = format!("{} {:?} {:#x} {:5}|", -5i128, i128::MIN, -1i128, 7i128);
    assert_eq!(
        shown,
        "-5 -170141183460469231731687303715884105728 0xffffffffffffffffffffffffffffffff     7|"
    );
}

#[test]
#[should_panic(expected = "name: x")]
fn shown_as_it_fails() {
    let name: Cow<'_, str> = format!("name: {}", "x").into();
    panic!("{}", name);
}
