//! What depends on how a key is hashed.
use rustc_hash::{FxBuildHasher, FxHasher};
use std::borrow::Borrow;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hash, Hasher};

/// What rustc-hash gives for all of `every_branch`.
const TOTAL: u64 = 177525377979905970;

fn of(hash: impl Fn(&mut FxHasher)) -> u64 {
    let mut hasher = FxHasher::default();
    hash(&mut hasher);
    hasher.finish()
}
fn bytes(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i * 37 + 11) as u8).collect()
}
#[test]
fn every_branch() {
    let mut all = Vec::new();
    for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 34, 48, 49, 100] {
        let bytes = bytes(n);
        all.push(of(|h| bytes[..].hash(h)));
        all.push(of(|h| h.write(&bytes)));
    }
    let numbers = [
        of(|h| h.write_u8(255)),
        of(|h| h.write_u64(u64::MAX)),
        of(|h| 100u32.hash(h)),
        of(|h| "text".hash(h)),
        of(|h| {
            h.write_usize(3);
            "a".to_owned().hash(h);
            h.write_u32(7);
        }),
    ];
    assert_eq!(numbers[1..3], [6288842954450348564, 16751747135202103309]);
    assert_eq!(of(|_| ()), 0);
    let total = all.iter().chain(&numbers).fold(0u64, |a, x| a.rotate_left(5) ^ x);
    assert_eq!(total, TOTAL);
}

/// A name in a fixed field, which is hashed and found as its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Name([u8; 8]);
impl Name {
    fn new(text: &str) -> Self {
        let mut field = [0; 8];
        field[..text.len()].copy_from_slice(text.as_bytes());
        Name(field)
    }
    fn as_str(&self) -> &str {
        let len = self.0.iter().position(|&b| b == 0).unwrap_or(8);
        std::str::from_utf8(&self.0[..len]).unwrap()
    }
}
impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}
impl Borrow<str> for Name {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}
/// This has another hash than its text, so the text doesn't find it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Code([u8; 8]);
impl Borrow<str> for Code {
    fn borrow(&self) -> &str {
        std::str::from_utf8(&self.0).unwrap()
    }
}
pub fn found_by_text_only(codes: &HashSet<Code>) -> bool {
    codes.contains("eightlen")
}

#[test]
fn found_by_text() {
    let mut names = HashSet::from([Name::new("text"), Name::new("data")]);
    assert!(names.insert(Name::new("eightlen")) && !names.insert(Name::new("text")));
    for (text, is) in [("text", true), ("data", true), ("eightlen", true), ("tex", false), ("", false)] {
        assert_eq!(names.contains(text), is, "{text}");
    }
    assert!(names.contains(&Name::new("data")) && names.len() == 3);
    assert!(names.remove(&Name::new("text")) && !names.remove(&Name::new("text")));
    assert!(!names.contains("text") && !names.is_empty());
}

#[test]
fn a_text_in_the_key() {
    let mut pairs: HashMap<(Name, Name), u32> = HashMap::new();
    let at = |a, b| (Name::new(a), Name::new(b));
    for (i, (a, b)) in
        [("text", "a"), ("text", "b"), ("texta", ""), ("text", "a"), ("", "texta")].into_iter().enumerate()
    {
        *pairs.entry(at(a, b)).or_insert(10) += i as u32;
    }
    assert_eq!((pairs.len(), pairs[&at("text", "a")], pairs.get(&at("", "texta"))), (4, 13, Some(&14)));
    assert_eq!(pairs.get(&at("a", "text")), None);
    assert_eq!((pairs.remove(&at("texta", "")), pairs.len()), (Some(12), 3));
    let mut named: HashMap<Name, u32> = HashMap::new();
    named.insert(Name::new("data"), 1);
    named.insert(Name::new("text"), 2);
    named.insert(Name::new("data"), 3);
    assert_eq!((named.len(), named.get(&Name::new("data")), named.get(&Name::new("dat"))), (2, Some(&3), None));
}

#[test]
fn a_map_by_text() {
    let named = HashMap::from([(Name::new("data"), 1), (Name::new("text"), 2)]);
    assert_eq!((named.get("text"), named.get("tex"), named.contains_key("data")), (Some(&2), None, true));
}

type Names = hashbrown::HashMap<Box<[u8]>, u32, rustc_hash::FxBuildHasher>;

fn bound_or(names: &mut Names, name: &[u8], added: u32) -> u32 {
    *names.entry_ref(name).or_insert(added)
}

/// `and_modify` changes the entry on the way.
fn changed_and_added(names: &mut Names, name: &[u8]) {
    names.entry_ref(name).and_modify(|n| *n += 1).or_insert(0);
}

#[test]
fn an_entry_by_reference() {
    let mut names = Names::default();
    let key = b"text".to_vec();
    assert_eq!((bound_or(&mut names, &key, 1), bound_or(&mut names, &key, 2)), (1, 1));
    assert_eq!((bound_or(&mut names, b"", 3), names.len()), (3, 2));
    *names.entry_ref(&key[1..]).or_insert_with(|| 5) += 1;
    *names.entry_ref(&key[1..]).or_insert_with(|| 7) += 1;
    *names.get_mut(&key[..]).unwrap() = 9;
    assert_eq!((names[&b"ext"[..]], names[&b"text"[..]], names.get(&b"none"[..])), (7, 9, None));
}

#[test]
fn an_entry_changed_on_the_way() {
    let mut names = Names::default();
    changed_and_added(&mut names, b"a");
    changed_and_added(&mut names, b"a");
    assert_eq!(names[&b"a"[..]], 1);
}

/// rustc-hash gives these to Rust.
#[test]
fn a_hash_at_once() {
    let one = |bytes: &[u8]| FxBuildHasher.hash_one(bytes);
    assert_eq!(one(b"abc"), of(|h| b"abc"[..].hash(h)));
    let mut hasher = FxBuildHasher.build_hasher();
    hasher.write(b"abc");
    assert_ne!(hasher.finish(), one(b"abc"));
    assert_eq!(FxBuildHasher.hash_one((7u64, 9usize)), 16182963210115079617);
}

/// A key that holds others like it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Nested {
    name: String,
    within: Vec<Nested>,
}
pub fn nested(of: &[Nested]) -> usize {
    let mut seen: HashMap<&Nested, u32> = HashMap::new();
    for one in of {
        *seen.entry(one).or_insert(0) += 1;
    }
    seen.len()
}

/// Keys of more parts than Blood hashes.
pub fn firsts(rows: &[(String, u64, u64, Option<usize>, bool)]) -> (usize, Vec<u32>) {
    let mut seen = HashMap::new();
    let mut again = Vec::new();
    for (at, (name, a, b, c, d)) in rows.iter().enumerate() {
        let key = (name.as_str(), *a, *b, *c, *d);
        let at = at as u32;
        if *seen.entry(key).or_insert(at) < at {
            again.push(at);
        }
    }
    let known = seen.contains_key(&("a", 1, 2, None, false));
    if let Some(at) = seen.get(&("b", 1, 2, Some(3), true)) {
        again.push(*at + 100);
    }
    let mut six: HashSet<(u8, u16, u32, i64, char, bool)> = HashSet::new();
    let news = [
        six.insert((1, 2, 3, -4, 'e', true)),
        six.insert((1, 2, 3, -4, 'e', true)),
        six.insert((1, 2, 3, -4, 'f', true)),
    ];
    (seen.len() * 100 + usize::from(known) * 10 + news.iter().filter(|n| **n).count(), again)
}
#[test]
fn many_parts() {
    let row = |name: &str, a, c, d| (name.to_owned(), a, 2, c, d);
    let rows = [
        row("a", 1, None, false),
        row("b", 1, Some(3), true),
        row("a", 1, None, false),
        row("a", 1, None, true),
        row("b", 2, Some(3), true),
        row("b", 1, Some(3), true),
    ];
    assert_eq!(firsts(&rows), (412, vec![2, 5, 101]));
    assert_eq!(firsts(&rows[1..2]), (102, vec![100]));
}

/// A table whose keys are references, and a list from `?`.
pub struct Image<'a> {
    text: &'a [u8],
    table: Option<usize>,
    row: Row,
}
#[derive(Default)]
pub struct Row {
    dynamic: Option<Dynamic>,
    sizes: Vec<u32>,
}
pub struct Dynamic {
    list: Vec<(u64, u64)>,
}
impl Dynamic {
    fn get(&self, tag: u64) -> Option<(u64, u64)> {
        self.list.iter().copied().find(|r| r.0 == tag)
    }
}
impl std::ops::Deref for Image<'_> {
    type Target = Row;
    fn deref(&self) -> &Row {
        &self.row
    }
}
#[derive(Clone, Copy)]
pub struct Symbol {
    name: u32,
    plain: bool,
}
impl<'a> Image<'a> {
    fn symbols(&self, table: usize) -> Option<Vec<Symbol>> {
        (table > 0)
            .then(|| (0..self.sizes.len()).map(|i| Symbol { name: i as u32, plain: self.sizes[i] > 1 }).collect())
    }
    fn name(&self, s: Symbol) -> Option<&'a [u8]> {
        let at = s.name as usize;
        self.text.get(at..at + 1)
    }
    pub fn unbound(&self, wanted: impl Fn(&[u8]) -> bool) -> Option<HashSet<&'a [u8]>> {
        let table = self.table?;
        let mut found: HashMap<&[u8], Option<u32>> = HashMap::default();
        for (index, symbol) in self.symbols(table)?.iter().enumerate().skip(1) {
            if let Some(name) = self.name(*symbol)
                && wanted(name)
            {
                found.entry(name).and_modify(|only| *only = None).or_insert(symbol.plain.then_some(index as u32));
            }
        }
        let mut free: HashSet<u32> = found.values().copied().flatten().collect();
        if free.is_empty() {
            return None;
        }
        let skipped = self.dynamic.as_ref()?.get(7).map(|(_, at)| at);
        free.remove(&(skipped? as u32));
        found.retain(|_, index| index.is_some_and(|index| free.contains(&index)));
        (!found.is_empty()).then(|| found.into_keys().collect())
    }
    pub fn has(&self, name: &[u8]) -> bool {
        self.unbound(|other| other == name).is_some()
    }
    pub fn at(&self) -> Option<u64> {
        self.dynamic.as_ref().and_then(|d| d.get(7)).map(|(_, at)| at)
    }
}
#[test]
fn names_that_stay() {
    let row = Row { dynamic: Some(Dynamic { list: vec![(1, 2), (7, 3)] }), sizes: vec![2, 2, 0, 5, 9, 9] };
    let mut image = Image { text: b"xabcdd", table: Some(1), row };
    assert_eq!(image.at(), Some(3));
    let mut all: Vec<_> = image.unbound(|_| true).unwrap_or_default().into_iter().collect();
    all.sort();
    assert_eq!(all, [b"a"]);
    assert_eq!([&b"a"[..], b"b", b"c", b"d", b"x"].map(|n| image.has(n)), [true, false, false, false, false]);
    image.table = Some(0);
    assert!(image.unbound(|_| true).is_none());
}
#[test]
fn keeps_by_reference() {
    let words = ["a", "bb", "ccc", "dd"];
    let mut set: HashSet<&str> = words.into_iter().collect();
    set.retain(|w| w.len() == 2);
    assert!(set.len() == 2 && set.contains("bb") && !set.contains("a"));
    let mut map: HashMap<&str, usize> = words.iter().map(|w| (*w, w.len())).collect();
    map.retain(|w, n| {
        *n += 1;
        *n > 2 && !w.starts_with('d')
    });
    assert_eq!((map.len(), map.get("bb"), map.get("ccc"), map.get("dd")), (2, Some(&3), Some(&4), None));
}

#[test]
fn joined_lists() {
    let names: Vec<Vec<u8>> = vec![b"ab".to_vec(), Vec::new(), b"c".to_vec()];
    assert_eq!(names.join(&0), b"ab\0\0c");
    assert_eq!(names[..1].join(&7), b"ab");
    assert_eq!(names.join(&b", "[..]), b"ab, , c");
    let parts: [&[u32]; 2] = [&[1, 2], &[3]];
    assert_eq!((parts.join(&9), names[..0].join(&1).len()), (vec![1, 2, 9, 3], 0));
}

fn same_ends(a: &[u8], b: &[u8]) -> Option<bool> {
    let end = |x: &[u8]| Some(x.get(x.len().checked_sub(2)?..)?.to_vec());
    Some(end(a)? == end(b)?)
}
#[test]
fn own_lists_from_two_questions() {
    assert_eq!((same_ends(b"abc", b"xbc"), same_ends(b"abc", b"abd")), (Some(true), Some(false)));
    assert_eq!((same_ends(b"a", b"abd"), same_ends(b"abd", b"")), (None, None));
}
