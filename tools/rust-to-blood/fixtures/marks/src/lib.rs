//! Hash tables whose keys have no order.
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Global(u32),
    Local(u16, u32),
}

#[derive(Default)]
pub struct Table {
    slots: HashMap<Target, usize>,
    keys: Vec<Target>,
    canonical: HashSet<Target>,
}

impl Table {
    fn add(&mut self, key: Target, most: usize) -> bool {
        if let Entry::Vacant(e) = self.slots.entry(key) {
            if self.keys.len() == most {
                return false;
            }
            e.insert(self.keys.len());
            self.keys.push(key);
        }
        true
    }

    fn taken(&self) -> Vec<bool> {
        let mut taken = vec![false; self.keys.len()];
        for slot in self.canonical.iter().filter_map(|target| self.slots.get(target)) {
            taken[*slot] = true;
        }
        taken
    }
}

fn marked(set: &HashSet<usize>) -> [u8; 4] {
    let mut list = [0; 4];
    for &i in set {
        list[i] = 7;
    }
    list
}

pub fn chained(set: &HashSet<usize>) -> [usize; 3] {
    let mut list = [0, 1, 2];
    for &i in set {
        list[list[i]] = 0;
    }
    list
}
pub fn numbered(set: &HashSet<usize>) -> Vec<usize> {
    let mut list = vec![0, 1, 2];
    for &i in set {
        list[0] = i;
    }
    list
}
pub fn counted(set: &HashSet<usize>, cell: &Cell<usize>) -> Vec<usize> {
    let mut list = vec![0, 1, 2];
    for _ in set {
        list[cell.replace(cell.get() + 1)] = 0;
    }
    list
}

pub fn loose(items: &HashSet<PathBuf>) -> HashMap<PathBuf, u8> {
    let mut found: HashMap<PathBuf, u8> = HashMap::new();
    found.extend(items.iter().map(|p| (p.clone(), 0)));
    found
}

#[test]
fn table() {
    let mut table = Table::default();
    let keys = [Target::Global(3), Target::Local(1, 2), Target::Global(3), Target::Local(2, 1), Target::Global(9)];
    assert_eq!(keys.map(|k| table.add(k, 3)), [true, true, true, true, false]);
    table.canonical.extend([Target::Local(2, 1), Target::Global(3), Target::Global(8)]);
    assert_eq!((table.taken(), table.keys.len()), (vec![true, false, true], 3));
    assert_eq!(marked(&HashSet::from([1, 3])), [0, 7, 0, 7]);
}

#[test]
fn near_misses() {
    let one = HashSet::from([1]);
    assert_eq!((chained(&one), numbered(&one), counted(&one, &Cell::new(2))), ([0, 0, 2], vec![1, 1, 2], vec![0, 1, 0]));
    let mut paths = HashSet::new();
    paths.insert(PathBuf::from("a"));
    assert_eq!(loose(&paths).len(), 1);
}

#[test]
#[should_panic(expected = "index out of bounds")]
fn outside() {
    marked(&HashSet::from([4]));
}

/// Maps in the values of a map.
#[derive(Default)]
struct Index(HashMap<usize, (u32, HashMap<u32, u32>)>);

impl Index {
    fn find(&mut self, file: usize, id: u32, items: &[(u32, u32)]) -> Option<u32> {
        let (asked, index) = self.0.entry(file).or_default();
        *asked = asked.saturating_add(1);
        if *asked <= 1 {
            return items.iter().find(|i| i.0 == id).map(|i| i.1);
        }
        if *asked == 2 {
            items.iter().for_each(|i| _ = index.entry(i.0).or_insert(i.1));
        }
        index.get(&id).copied()
    }
}

#[test]
fn nested() {
    let mut index = Index::default();
    let items = [(4, 1), (5, 2), (4, 3)];
    assert_eq!((index.find(1, 4, &items), index.find(1, 4, &items), index.find(1, 5, &[])), (Some(1), Some(1), Some(2)));
    assert_eq!((index.find(2, 5, &items), index.find(1, 6, &[]), index.0.len()), (Some(2), None, 2));
    assert_eq!((index.0[&1].0, index.0[&1].1.len(), index.0[&2].1.len()), (4, 2, 0));
}
