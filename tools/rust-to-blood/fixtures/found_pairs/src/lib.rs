//! Keys that compare and hash by hand, lookups by a known hash, and lists that one loop reads.
use hashbrown::hash_map::RawEntryMut;
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::collections::HashMap;
use std::hash::{BuildHasher, Hash, Hasher};

/// A name whose letters are the same in both cases.
#[derive(Clone, Copy)]
struct Name<'a>(&'a [u8]);
impl PartialEq for Name<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.eq_ignore_ascii_case(other.0)
    }
}
impl Eq for Name<'_> {}
impl Hash for Name<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        for byte in self.0 {
            state.write_u8(byte.to_ascii_lowercase());
        }
        state.write_usize(self.0.len());
    }
}

#[test]
fn a_key_with_its_own_hash() {
    let names: [&[u8]; 5] = [b"Kernel32.dll", b"USER32.dll", b"KERNEL32.DLL", b"", b"user32.dll"];
    let mut at: FxHashMap<Name, usize> = FxHashMap::default();
    let mut seen = Vec::new();
    for name in names {
        let next = at.len();
        seen.push(*at.entry(Name(name)).or_insert(next));
    }
    assert_eq!(seen, [0, 1, 0, 2, 1]);
    assert_eq!((at.len(), at.get(&Name(b"User32.DLL")), at.contains_key(&Name(b"a"))), (3, Some(&1), false));
}

type Table<'a> = hashbrown::HashMap<&'a str, (u32, u32), FxBuildHasher>;

fn put<'a>(table: &mut Table<'a>, name: &'a str, value: (u32, u32)) -> Option<(u32, u32)> {
    let hash = table.hasher().hash_one(name);
    match table.raw_entry_mut().from_key_hashed_nocheck(hash, name) {
        RawEntryMut::Occupied(mut entry) => Some(entry.insert(value)),
        RawEntryMut::Vacant(entry) => {
            entry.insert_hashed_nocheck(hash, name, value);
            None
        }
    }
}
fn take(table: &mut Table<'_>, name: &str) -> Option<(u32, u32)> {
    let hash = table.hasher().hash_one(name);
    match table.raw_entry_mut().from_key_hashed_nocheck(hash, name) {
        RawEntryMut::Occupied(entry) => Some(entry.remove()),
        RawEntryMut::Vacant(_) => None,
    }
}

#[test]
fn a_key_whose_hash_is_known() {
    let mut table: Table = Table::default();
    assert_eq!((put(&mut table, "a", (1, 2)), put(&mut table, "b", (3, 4))), (None, None));
    assert_eq!(put(&mut table, "a", (5, 6)), Some((1, 2)));
    let hash = table.hasher().hash_one("a");
    let found = table.raw_entry().from_key_hashed_nocheck(hash, "a");
    assert_eq!(found.map(|(key, value)| (key.len(), value.0)), Some((1, 5)));
    let none = table.hasher().hash_one("c");
    assert!(table.raw_entry().from_key_hashed_nocheck(none, "c").is_none());
    assert_eq!((take(&mut table, "a"), take(&mut table, "a"), table.len()), (Some((5, 6)), None, 1));
}

#[test]
fn a_key_and_its_value() {
    let table: FxHashMap<&str, u32> = [("one", 1), ("three", 3)].into_iter().collect();
    let sought = String::from("three");
    assert_eq!(table.get_key_value(sought.as_str()), Some((&"three", &3)));
    assert_eq!(table.get_key_value("two"), None);
}

struct Texts {
    names: Vec<String>,
}
enum Lists {
    One(Texts),
    Many(Vec<Texts>),
}
fn longest(lists: &Lists, at: usize) -> Option<usize> {
    let texts = match lists {
        Lists::One(texts) => texts,
        Lists::Many(all) => &all[at % all.len()],
    };
    texts.names.iter().map(|name| name.len()).max()
}
#[test]
fn a_payload_is_lent() {
    let of = |names: &[&str]| Texts { names: names.iter().map(|&n| n.to_owned()).collect() };
    assert_eq!(longest(&Lists::One(of(&["ab", "c"])), 3), Some(2));
    assert_eq!(longest(&Lists::Many(vec![of(&["ab"]), of(&[])]), 3), None);
}

fn cached(at: u32, table: &mut Option<HashMap<u32, u32>>) -> u32 {
    let known = table.get_or_insert_with(HashMap::new);
    *known.entry(at).or_insert_with(|| at * 2)
}
#[test]
fn a_table_that_is_made_when_needed() {
    let mut table = None;
    assert_eq!((cached(4, &mut table), cached(4, &mut table), cached(5, &mut table)), (8, 8, 10));
    assert_eq!(table.map(|t| t.len()), Some(2));
}

fn nth<'a>(names: impl Iterator<Item = &'a str>, n: usize) -> Option<String> {
    let mut names: Vec<&str> = names.collect();
    if names.len() <= n || names.iter().any(|name| name.is_empty()) {
        return None;
    }
    Some((*names.select_nth_unstable(n).1).to_owned())
}
#[test]
fn the_item_that_would_be_there() {
    let names = [("d", 1), ("a", 2), ("c", 3), ("b", 4), ("a", 5)];
    let of = |n| nth(names.iter().map(|(name, _)| *name), n);
    assert_eq!((of(0).as_deref(), of(2).as_deref(), of(4).as_deref(), of(5)), (Some("a"), Some("b"), Some("d"), None));
    assert_eq!(nth(["", "a"].into_iter(), 1), None);
}

#[test]
fn one_loop_or_many_turns() {
    let words = [String::from("ab"), String::from("c")];
    let mut all = words.iter();
    let mut seen = Vec::new();
    // The second turn finds the iterator at its end.
    for turn in 0..2 {
        for word in all.by_ref() {
            seen.push((turn, word.len()));
        }
    }
    assert_eq!(seen, [(0, 2), (0, 1)]);
}

#[test]
fn the_places_of_texts() {
    let owned: Vec<String> = ["b", "a", "b"].iter().map(|&s| s.to_owned()).collect();
    let last: FxHashMap<_, _> = owned.iter().enumerate().map(|(i, name)| (name.as_str(), i)).collect();
    assert_eq!((last["a"], last["b"], last.len()), (1, 2, 2));
}
