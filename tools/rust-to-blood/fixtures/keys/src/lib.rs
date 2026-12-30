//! Hash tables whose keys hold what Blood hashes only by hand: arrays and `&str`.
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};

type Run = ([u8; 8], [u8; 16]);

#[derive(PartialEq, Eq)]
pub struct Unit<'a> {
    stem: &'a str,
    codegen: bool,
}

impl<'a> Unit<'a> {
    fn new(file: &'a str) -> Self {
        match file.strip_suffix(".o") {
            Some(stem) => Self { stem, codegen: true },
            None => Self { stem: file, codegen: false },
        }
    }
}

impl std::hash::Hash for Unit<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write(self.stem.as_bytes());
        state.write_u8(if self.codegen { 0xfe } else { 0xff });
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Build {
    id: [u8; 4],
    age: u32,
    words: [u16; 2],
}

fn firsts<'a>(names: &[&'a str]) -> HashMap<Unit<'a>, usize> {
    let mut seen = HashMap::new();
    for (i, name) in names.iter().enumerate() {
        if !seen.contains_key(&Unit::new(name)) {
            seen.insert(Unit::new(name), i);
        }
    }
    seen
}

fn spans(keys: &[[u8; 2]]) -> Vec<(usize, usize)> {
    let mut seen: HashMap<[u8; 2], (usize, Vec<usize>)> = HashMap::new();
    for (i, &key) in keys.iter().enumerate() {
        match seen.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert((i, Vec::new()));
            }
            Entry::Occupied(mut entry) => {
                let (n, all) = entry.get_mut();
                *n += usize::from(entry_key(key));
                all.push(i);
                entry.into_mut().1.push(9);
            }
        }
    }
    keys.iter().map(|key| (seen[key].0, seen[key].1.len())).collect()
}

fn entry_key(key: [u8; 2]) -> u8 {
    key[0]
}

pub fn queues<'a>(names: &[&'a str]) -> HashMap<Unit<'a>, Vec<usize>> {
    let mut all: HashMap<Unit<'a>, Vec<usize>> = HashMap::new();
    for (i, name) in names.iter().enumerate() {
        all.entry(Unit::new(name)).or_default().push(i);
    }
    all
}

fn runs(bytes: &[u8]) -> Option<HashSet<Run>> {
    let mut all = HashSet::new();
    for part in bytes.chunks(24) {
        if part[0] == 0 {
            all.clear();
        } else {
            all.insert((part[..8].try_into().ok()?, part[8..].try_into().ok()?));
        }
    }
    Some(all)
}

#[test]
fn texts() {
    let all = firsts(&["a.o", "a", "b", "a.o", "a"]);
    assert_eq!(all.len(), 3);
    assert_eq!((all.get(&Unit::new("a.o")), all.get(&Unit::new("a"))), (Some(&0), Some(&1)));
    assert_eq!((all.get(&Unit::new("b")), all.get(&Unit::new("b.o"))), (Some(&2), None));
}

#[test]
fn entered() {
    assert_eq!(spans(&[[1, 2], [3, 4], [1, 2], [2, 1], [1, 2]]), [(2, 4), (1, 0), (2, 4), (3, 0), (2, 4)]);
}

#[test]
fn arrays() {
    let (first, second) = (([1; 8], [2; 16]), ([1; 8], [3; 16]));
    let mut bytes = vec![1; 8];
    bytes.extend([2; 16]);
    assert_eq!(runs(&bytes), Some(HashSet::from([first])));
    bytes.extend([1; 8]);
    bytes.extend([3; 16]);
    assert_eq!(runs(&bytes), Some(HashSet::from([second, first])));
    assert!(runs(&bytes).is_some_and(|all| all.contains(&second) && !all.contains(&([0; 8], [2; 16]))));
    bytes.extend([0; 24]);
    assert_eq!(runs(&bytes), Some(HashSet::new()));
    assert!(runs(&[1; 32]).is_none());
}

#[test]
fn proofs() {
    let mut seen = HashMap::new();
    for n in 0..6u8 {
        let key = [n % 4; 16];
        if let Some(old) = seen.get(&key) {
            assert_eq!(*old, n - 4);
        }
        seen.insert(key, n);
    }
    assert_eq!((seen.len(), seen[&[1; 16]], seen.remove(&[3; 16])), (4, 5, Some(3)));
    *seen.entry([9; 16]).or_insert(0) += 7;
    assert_eq!(seen.get(&[9; 16]).copied(), Some(7));
}

#[test]
fn builds() {
    let one = Build { id: *b"abcd", age: 1, words: [1, 2] };
    let mut all = HashMap::from([(one, "one")]);
    assert_eq!(all.insert(Build { age: 2, ..one }, "two"), None);
    assert_eq!(all.insert(Build { words: [1, 2], ..one }, "three"), Some("one"));
    assert_eq!(all.get(&one), Some(&"three"));
}
