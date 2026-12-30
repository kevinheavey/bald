//! Items that are numbered by their places in a list.
use bald_wasm_binary::Ref;
use hashbrown::hash_map::Entry;
use hashbrown::{HashMap, HashSet};
use std::collections::{BTreeMap, btree_map};
use std::hash::Hash;

/// The place of the item with this key in `items`. `ids` has the place of each key so far. An item that is new goes to the end.
#[inline]
pub fn intern<K: Eq + Hash, T>(ids: &mut HashMap<K, u32>, items: &mut Vec<T>, key: K, item: impl FnOnce() -> T) -> u32 {
    match ids.entry(key) {
        Entry::Occupied(known) => *known.get(),
        Entry::Vacant(new) => {
            let id = items.len() as u32;
            items.push(item());
            new.insert(id);
            id
        }
    }
}

/// Put the items in the given order, which has each old place once, and return the new place of each.
pub fn arrange<T: Clone>(items: &mut Vec<T>, order: &[u32]) -> Vec<u32> {
    let mut places = vec![0; items.len()];
    for (new, &old) in order.iter().enumerate() {
        places[old as usize] = new as u32;
    }
    let mut moved = Vec::with_capacity(items.len());
    for &old in order {
        moved.push(items[old as usize].clone());
    }
    *items = moved;
    places
}

/// The functions with an entry in the table, each once, in the order of their entries.
#[derive(Default)]
pub struct Entries {
    functions: Vec<u64>,
    known: HashSet<u64>,
}
impl Entries {
    /// Give a function an entry, unless it has one.
    #[inline]
    pub fn add(&mut self, function: u64) {
        if self.known.insert(function) {
            self.functions.push(function);
        }
    }
    pub fn functions(&self) -> &[u64] {
        &self.functions
    }
    pub fn into_functions(self) -> Vec<u64> {
        self.functions
    }
}

/// What an undefined symbol is to a link: its kind, its name and its value, if it has one.
pub type Missing<'a> = (u8, &'a str, Option<u64>);

/// The globals that hold addresses of symbols, for position-independent code. A loader fills in those that it supplies. The
/// module's own follow each other from `first` on.
pub struct AddressGlobals<'a> {
    of: BTreeMap<Ref, u32>,
    first: u32,
    /// The first symbol of each global that is the module's own.
    own: Vec<Ref>,
    missing: HashMap<Missing<'a>, u32>,
}
impl<'a> AddressGlobals<'a> {
    pub fn new(supplied: BTreeMap<Ref, u32>, first: u32) -> Self {
        Self { of: supplied, first, own: Vec::new(), missing: HashMap::new() }
    }
    /// Give a symbol a global, unless it has one. Objects that miss the same symbol share it.
    #[inline]
    pub fn add(&mut self, r: Ref, missing: impl FnOnce() -> Option<Missing<'a>>) {
        if let btree_map::Entry::Vacant(entry) = self.of.entry(r) {
            let place = if let Some(key) = missing() {
                intern(&mut self.missing, &mut self.own, key, || r)
            } else {
                self.own.push(r);
                self.own.len() as u32 - 1
            };
            entry.insert(self.first + place);
        }
    }
    /// The global of each symbol, and the first symbol of each that is the module's own.
    pub fn finish(self) -> (BTreeMap<Ref, u32>, Vec<Ref>) {
        (self.of, self.own)
    }
}

#[test]
fn places_follow_the_items() {
    let (mut ids, mut items) = (HashMap::new(), Vec::new());
    let places: Vec<_> =
        ["b", "a", "b", "c"].map(|key| intern(&mut ids, &mut items, key, || key.to_uppercase())).into();
    assert_eq!((places, &items[..]), (vec![0, 1, 0, 2], &["B", "A", "C"].map(String::from)[..]));
    assert_eq!(arrange(&mut items, &[1, 2, 0]), [2, 0, 1]);
    assert_eq!(items, ["A", "C", "B"]);
}
