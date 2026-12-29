//! Trees of structs that hold references.
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Clone, Debug, PartialEq)]
enum Bytes<'a> {
    Borrowed(&'a [u8]),
    Owned(Vec<u8>),
    Named { name: &'a str, size: u32 },
    Empty,
}

#[derive(Clone, Debug, PartialEq)]
struct Rows<'a> {
    count: u32,
    data: Bytes<'a>,
    pair: (&'a str, u8),
    owned: Vec<u8>,
    hash: [u8; 4],
}

impl Rows<'_> {
    fn size(&self) -> usize {
        let data = match &self.data {
            Bytes::Borrowed(b) => b.len(),
            Bytes::Owned(b) => b.len() * 10,
            Bytes::Named { name, size } => name.len() * 100 + *size as usize,
            Bytes::Empty => 0,
        };
        data + self.count as usize * 1000 + self.pair.0.len() + self.owned.len()
    }
}

struct State<'a> {
    owners: [BTreeMap<u32, Rows<'a>>; 2],
}

fn rows<'a>(count: u32, data: Bytes<'a>, text: &'a str) -> Rows<'a> {
    Rows { count, data, pair: (text, 7), owned: vec![1; count as usize], hash: [count as u8; 4] }
}

fn read<'a>(bytes: &'a [u8], text: &'a str) -> State<'a> {
    let mut owners: [BTreeMap<u32, Rows<'a>>; 2] = std::array::from_fn(|_| BTreeMap::new());
    owners[0].insert(5, rows(1, Bytes::Borrowed(&bytes[1..3]), &text[..1]));
    owners[0].insert(2, rows(2, Bytes::Named { name: text, size: 9 }, text));
    owners[1].insert(3, rows(3, Bytes::Owned(vec![4]), ""));
    owners[1].insert(4, rows(4, Bytes::Empty, ""));
    if owners[0].last_key_value().is_some_and(|(&old, rows)| old >= 5 && rows.count == 1) {
        owners[0].insert(9, rows(0, Bytes::Empty, "abc"));
    }
    State { owners }
}

fn found<'s>(state: &'s State<'_>, owner: u32) -> Option<usize> {
    let rows = state.owners[0].get(&owner)?;
    Some(rows.size())
}

#[test]
fn rows_in_a_tree() {
    let bytes = vec![1, 2, 3, 4];
    let state = read(&bytes, "ab");
    assert_eq!((found(&state, 5), found(&state, 2), found(&state, 7)), (Some(1004), Some(2213), None));
    let mut all = Vec::new();
    for (&owner, rows) in &state.owners[0] {
        all.push((owner, rows.size(), rows.pair.0.len()));
    }
    assert_eq!(all, [(2, 2213, 2), (5, 1004, 1), (9, 3, 3)]);
    assert_eq!(state.owners[1].values().map(Rows::size).sum::<usize>(), 7017);
    assert_eq!(state.owners[1].range(..4).next_back().map(|(&owner, rows)| (owner, rows.size())), Some((3, 3013)));
    assert_eq!(state.owners[1][&4].hash, [4; 4]);
    let copy = state.owners[0].get(&5).cloned();
    assert_eq!(copy, Some(rows(1, Bytes::Borrowed(&[2, 3]), "a")));
}

struct Read<'a> {
    data: &'a [u8],
    path: &'a Path,
}

#[test]
fn what_was_read() {
    let mut files: BTreeMap<String, Read<'_>> = BTreeMap::new();
    files.insert("b".to_owned(), Read { data: b"xyz", path: Path::new("/a/b") });
    let first = files.get("b").unwrap();
    assert_eq!((first.data, first.path), (&b"xyz"[..], Path::new("/a/b")));
    files.insert("b".to_owned(), Read { data: b"", path: Path::new("") });
    assert_eq!((files.len(), files["b"].data.len()), (1, 0));
}

// Refused: the tree would change a copy, or be ordered by one.
pub fn changed(files: &mut BTreeMap<u32, Read<'_>>) {
    if let Some(read) = files.get_mut(&1) {
        read.data = &read.data[1..];
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Key<'a> {
    name: &'a str,
}

pub fn keyed(keys: &BTreeSet<Key<'_>>) -> usize {
    keys.len()
}

pub struct Counted<'a> {
    name: &'a str,
    count: Cell<u32>,
}

pub fn counted(all: &BTreeMap<u32, Counted<'_>>) {
    if let Some(one) = all.get(&1) {
        one.count.set(one.name.len() as u32);
    }
}
