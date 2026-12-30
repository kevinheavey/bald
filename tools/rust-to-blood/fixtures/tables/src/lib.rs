//! `hashbrown::HashTable`, whose hashes and comparisons come from here.
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

struct Named {
    hash: u64,
    name: String,
    count: u32,
}

/// Everything has one of seven hashes, so items share them.
fn hash(name: &str) -> u64 {
    name.bytes().fold(0u64, |a, b| a.wrapping_mul(31).wrapping_add(b as u64)) % 7
}

#[derive(Default)]
struct Names {
    table: HashTable<Named>,
}

impl Names {
    fn count(&mut self, name: &str) -> u32 {
        let hash = hash(name);
        match self.table.entry(hash, |n| n.name == name, |n| n.hash) {
            Entry::Occupied(mut found) => {
                found.get_mut().count += 1;
                found.get().count
            }
            Entry::Vacant(free) => {
                free.insert(Named { hash, name: name.to_owned(), count: 1 });
                1
            }
        }
    }
    fn get(&self, name: &str) -> Option<&Named> {
        self.table.find(hash(name), |n| n.name == name)
    }
    fn forget(&mut self, name: &str) -> Option<u32> {
        let found = self.table.find_entry(hash(name), |n| n.name == name);
        let (old, _) = found.ok()?.remove();
        Some(old.count)
    }
    fn total(&self) -> u32 {
        self.table.iter().map(|n| n.count).sum()
    }
}

#[test]
fn counts_and_removals() {
    let mut names = Names::default();
    assert!(names.table.is_empty());
    for i in 0..500u32 {
        names.count(&format!("n{}", i * i % 61));
    }
    let kept = names.table.len();
    let total = names.total();
    assert_eq!(total, 500);
    let mut gone = 0;
    let mut taken = 0;
    for i in 0..70 {
        let name = format!("n{i}");
        if i % 3 != 0 {
            let there = names.get(&name).is_some();
            let old = names.forget(&name);
            assert_eq!(there, old.is_some());
            gone += old.is_some() as usize;
            taken += old.unwrap_or(0);
            assert!(names.get(&name).is_none());
            assert_eq!(names.forget(&name), None);
        }
    }
    assert!(gone > 10);
    assert_eq!(names.table.len(), kept - gone);
    assert_eq!(names.total(), total - taken);
    for i in 0..70 {
        let name = format!("n{i}");
        if let Some(found) = names.get(&name) {
            assert_eq!(found.name, name);
            assert_eq!(i % 3, 0);
        }
    }
    assert_eq!(names.count("n1"), 1);
    assert_eq!(names.count("n1"), 2);
    names.table.clear();
    assert!(names.get("n1").is_none());
    assert_eq!(names.table.len(), 0);
}

/// Items that are numbers, found by what they stand for.
#[test]
fn indices() {
    let words = ["b", "a", "b", "c", "a", "d", "b"];
    let mut table: HashTable<u32> = HashTable::with_capacity(words.len());
    let mut distinct: Vec<&str> = Vec::new();
    let ids: Vec<u32> = words
        .iter()
        .map(|word| {
            let new = distinct.len() as u32;
            let id = *table
                .entry(hash(word), |&id| distinct[id as usize] == *word, |&id| hash(distinct[id as usize]))
                .or_insert(new)
                .get();
            if id == new {
                distinct.push(word);
            }
            id
        })
        .collect();
    assert_eq!(ids, [0, 1, 0, 2, 1, 3, 0]);
    assert_eq!(distinct, ["b", "a", "c", "d"]);
}

#[test]
fn made_only_if_new() {
    let mut table: HashTable<(u64, u32)> = HashTable::new();
    let mut made = 0;
    for key in [5u64, 6, 5, 12, 6, 12, 19] {
        let item = table.entry(key % 7, |&(k, _)| k == key, |&(k, _)| k % 7).or_insert_with(|| {
            made += 1;
            (key, made)
        });
        assert_eq!(item.get().0, key);
    }
    assert_eq!(made, 4);
    assert_eq!(table.find(5, |&(k, _)| k == 19), Some(&(19, 4)));
}

fn slot(table: &mut HashTable<(u64, u32)>, key: u64) -> Option<&mut u32> {
    table.find_mut(key % 7, |&(k, _)| k == key).map(|item| &mut item.1)
}

#[test]
fn changed_in_place() {
    let mut table = HashTable::new();
    for key in 0..40u64 {
        table.insert_unique(key % 7, (key, key as u32 * 2), |&(k, _)| k % 7);
    }
    if let Some(value) = slot(&mut table, 33) {
        *value += 1;
    }
    assert!(slot(&mut table, 40).is_none());
    assert_eq!(table.find(33 % 7, |&(k, _)| k == 33).map(|item| item.1), Some(67));
    if let Ok(entry) = table.find_entry(33 % 7, |&(k, _)| k == 33) {
        entry.remove();
    }
    assert!(slot(&mut table, 33).is_none());
    assert_eq!(table.len(), 39);
    let mut left: Vec<u64> = table.iter().map(|&(k, _)| k).collect();
    left.sort_unstable();
    assert_eq!(left, (0..40).filter(|&k| k != 33).collect::<Vec<_>>());
}

/// Items that refer to a text of the caller.
fn firsts<'a>(text: &'a str) -> Vec<(usize, &'a str)> {
    let mut table: HashTable<(usize, &'a str)> = HashTable::new();
    let mut found = Vec::new();
    for (at, word) in text.split(' ').enumerate() {
        match table.entry(hash(word), |item| item.1 == word, |item| hash(item.1)) {
            Entry::Occupied(old) => found.push(*old.get()),
            Entry::Vacant(free) => _ = free.insert((at, word)),
        }
    }
    found
}
#[test]
fn views() {
    assert_eq!(firsts("a b a c b a"), [(0, "a"), (1, "b"), (0, "a")]);
}

/// Clones share their tables until one of them gets new ones.
#[derive(Clone, Default)]
struct Nodes {
    nodes: std::sync::Arc<Vec<Index>>,
}
#[derive(Clone, Default)]
struct Index {
    table: HashTable<u32>,
    longest: usize,
}
impl Nodes {
    fn add(&mut self, node: usize, x: u32) {
        let mut nodes = (*self.nodes).clone();
        while nodes.len() <= node {
            nodes.push(Index::default());
        }
        nodes[node].longest += 1;
        nodes[node].table.insert_unique(u64::from(x % 3), x, |x| u64::from(x % 3));
        self.nodes = std::sync::Arc::new(nodes);
    }
    fn has(&self, node: usize, x: u32) -> bool {
        self.nodes.get(node).is_some_and(|n| n.table.find(u64::from(x % 3), |&y| y == x).is_some())
    }
}
#[test]
fn shared_tables() {
    let mut nodes = Nodes::default();
    nodes.add(1, 7);
    let old = nodes.clone();
    nodes.add(1, 10);
    nodes.add(2, 4);
    assert!(nodes.has(1, 7) && nodes.has(1, 10) && nodes.has(2, 4));
    assert!(old.has(1, 7) && !old.has(1, 10) && !old.has(2, 4) && !old.has(0, 7));
    assert_eq!((nodes.nodes[1].longest, old.nodes[1].longest), (2, 1));
}

/// The order of the items would show.
pub fn listed(table: &HashTable<u32>) -> Vec<u32> {
    table.iter().copied().collect()
}
/// How often this is called depends on the table.
pub fn counted(table: &HashTable<u32>, calls: &std::cell::Cell<u32>) -> bool {
    table
        .find(1, |&x| {
            calls.set(calls.get() + 1);
            x == 1
        })
        .is_some()
}
