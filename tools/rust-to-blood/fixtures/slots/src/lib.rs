// A map with entries of its own, like Bald's by name: an enum that carries a `&mut`, a `match` that
// leads to one place by two ways, and `collect` into a type of the crate.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
struct Slots<V> {
    slots: Vec<u32>,
    entries: Vec<(u32, V)>,
}

impl<V> Default for Slots<V> {
    fn default() -> Self {
        Self { slots: Vec::new(), entries: Vec::new() }
    }
}

type Iter<'a, V> = std::iter::Map<std::slice::Iter<'a, (u32, V)>, fn(&'a (u32, V)) -> (&'a u32, &'a V)>;

impl<V> Slots<V> {
    fn find(&self, key: u32) -> Option<usize> {
        match self.slots.get(key as usize) {
            None | Some(0) => None,
            Some(&slot) => Some(slot as usize - 1),
        }
    }

    fn get(&self, key: u32) -> Option<&V> {
        Some(&self.entries[self.find(key)?].1)
    }

    fn entry(&mut self, key: u32) -> Entry<'_, V> {
        match self.find(key) {
            Some(index) => Entry::Occupied(OccupiedEntry { map: self, index }),
            None => Entry::Vacant(VacantEntry { map: self, key }),
        }
    }

    fn insert(&mut self, key: u32, value: V) -> Option<V> {
        match self.entry(key) {
            Entry::Occupied(mut entry) => Some(entry.insert(value)),
            Entry::Vacant(entry) => {
                entry.insert(value);
                None
            }
        }
    }

    fn iter(&self) -> Iter<'_, V> {
        self.entries.iter().map(|(key, value)| (key, value))
    }

    // The place depends on more than an index of one list.
    fn first_or_last(&mut self, first: bool) -> &mut V {
        let last = self.entries.len() - 1;
        if first {
            &mut self.entries[0].1
        } else {
            let at = last;
            &mut self.entries[at].1
        }
    }
}

enum Entry<'a, V> {
    Occupied(OccupiedEntry<'a, V>),
    Vacant(VacantEntry<'a, V>),
}

struct OccupiedEntry<'a, V> {
    map: &'a mut Slots<V>,
    index: usize,
}

struct VacantEntry<'a, V> {
    map: &'a mut Slots<V>,
    key: u32,
}

impl<'a, V> Entry<'a, V> {
    fn or_insert_with(self, value: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Self::Occupied(entry) => entry.into_mut(),
            Self::Vacant(entry) => entry.insert(value()),
        }
    }

    fn or_insert(self, value: V) -> &'a mut V {
        self.or_insert_with(|| value)
    }
}

impl<'a, V> OccupiedEntry<'a, V> {
    fn get_mut(&mut self) -> &mut V {
        &mut self.map.entries[self.index].1
    }

    fn into_mut(self) -> &'a mut V {
        &mut self.map.entries[self.index].1
    }

    fn insert(&mut self, value: V) -> V {
        std::mem::replace(self.get_mut(), value)
    }
}

impl<'a, V> VacantEntry<'a, V> {
    fn insert(self, value: V) -> &'a mut V {
        let Slots { slots, entries } = self.map;
        let at = self.key as usize;
        if at >= slots.len() {
            slots.resize((at + 1).next_power_of_two(), 0);
        }
        entries.push((self.key, value));
        slots[at] = entries.len() as u32;
        &mut entries.last_mut().expect("the entry just pushed").1
    }
}

impl<V> FromIterator<(u32, V)> for Slots<V> {
    fn from_iter<I: IntoIterator<Item = (u32, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        for (key, value) in entries {
            map.insert(key, value);
        }
        map
    }
}

fn low_bits(mut left: u64) -> Vec<u64> {
    let mut bits = Vec::new();
    while left != 0 {
        let bit = left.isolate_lowest_one();
        left ^= bit;
        bits.push(bit);
    }
    bits
}

// The address only saves time.
fn position(names: &[&[u8]], name: &[u8]) -> Option<usize> {
    names.iter().position(|&known| std::ptr::eq(known, name) || known == name)
}

fn same_text(a: &str, b: &str) -> bool {
    std::ptr::eq(a, b) || a == b
}

// Which list the place is in is known only when it runs.
fn of_two<'a>(a: &'a mut Slots<u32>, b: &'a mut Slots<u32>, first: bool) -> u32 {
    let entry = match first {
        true => OccupiedEntry { map: a, index: 0 },
        false => OccupiedEntry { map: b, index: 0 },
    };
    *entry.into_mut() += 1;
    a.entries[0].1 * 100 + b.entries[0].1
}

fn part<'a>(a: &'a mut [u32], b: &'a mut [u32], first: bool) -> &'a mut u32 {
    match first {
        true => &mut a[0],
        false => &mut b[0],
    }
}

fn of_lists(a: &mut [u32], b: &mut [u32]) {
    *part(a, b, false) += 1;
}

// The index is checked where the reference is made.
fn item(list: &mut Vec<u32>, at: usize) -> &mut u32 {
    &mut list[at]
}

// Two equal texts can be at two addresses.
fn same_place(a: &[u8], b: &[u8]) -> bool {
    std::ptr::eq(a, b)
}

fn same_or_other(a: &[u8], b: &[u8], c: &[u8]) -> bool {
    std::ptr::eq(a, b) || a == c
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn like_a_tree() {
        let (mut map, mut tree) = (Slots::default(), BTreeMap::new());
        let mut state = 1u64;
        for step in 0..500 {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let key = (state >> 33) as u32 % 40;
            if state >> 62 == 0 {
                *map.entry(key).or_insert(3) += step;
                *tree.entry(key).or_insert(3) += step;
            } else {
                assert_eq!(map.insert(key, step), tree.insert(key, step));
            }
            assert_eq!(map.get(key), tree.get(&key));
        }
        let mut sorted: Vec<_> = map.iter().map(|(&key, &value)| (key, value)).collect();
        sorted.sort_unstable();
        assert_eq!(sorted, tree.into_iter().collect::<Vec<_>>());
    }

    #[test]
    fn owned_values() {
        let mut map: Slots<Vec<String>> = Slots::default();
        for (key, word) in [(4, "a"), (1, "b"), (4, "c"), (9, "d"), (1, "e")] {
            map.entry(key).or_insert_with(Vec::new).push(word.to_owned());
        }
        assert_eq!(map.entries[0], (4, vec!["a".to_owned(), "c".to_owned()]));
        assert_eq!(map.get(1).map(|list| list.join("+")), Some("b+e".to_owned()));
        assert_eq!(map.insert(9, vec![]), Some(vec!["d".to_owned()]));
        map.first_or_last(false).push("f".to_owned());
        map.first_or_last(true).clear();
        assert_eq!(map.iter().map(|(_, list)| list.len()).collect::<Vec<_>>(), [0, 2, 1]);
    }

    #[test]
    fn the_closure_runs_only_for_a_free_slot() {
        let mut map: Slots<u32> = Slots::default();
        let mut made = 0;
        for key in [2, 2, 5, 2, 5] {
            let value = map.entry(key).or_insert_with(|| {
                made += 1;
                made * 10
            });
            *value += 1;
        }
        assert_eq!((made, map.entries), (2, vec![(2, 13), (5, 22)]));
    }

    #[test]
    fn matched_by_the_caller() {
        let mut map: Slots<u32> = [(3, 5), (8, 6), (3, 7)].into_iter().collect();
        for key in [3, 4] {
            if let Entry::Vacant(free) = map.entry(key) {
                *free.insert(key) *= 2;
            }
            match map.entry(key + 4) {
                Entry::Occupied(mut found) => *found.get_mut() += 100,
                Entry::Vacant(_) => {}
            }
        }
        assert_eq!(map.entries, [(3, 7), (8, 106), (4, 8)]);
    }

    #[test]
    fn sets_and_bits() {
        let mut set: BTreeSet<u32> = (0..20).collect();
        let mut seen = 0;
        set.retain(|key| {
            seen += key;
            key % 3 == 1
        });
        assert_eq!((seen, set.into_iter().collect::<Vec<_>>()), (190, vec![1, 4, 7, 10, 13, 16, 19]));
        assert_eq!(low_bits(0b1011_0000 | 1 << 63), [16, 32, 128, 1 << 63]);
        assert_eq!(0u32.isolate_lowest_one(), 0);
    }

    #[test]
    fn equal_names() {
        let names: [&[u8]; 3] = [b"a", b"bc", b"bd"];
        assert_eq!(position(&names, names[1]), Some(1));
        assert_eq!(position(&names, &[b'b', b'd']), Some(2));
        assert_eq!(position(&names, b"b"), None);
        assert!(same_text("ab", &format!("a{}", 'b')) && !same_text("ab", "a"));
    }

    #[test]
    #[should_panic(expected = "index out of bounds: the len is 1 but the index is 9")]
    fn an_item_that_nobody_uses() {
        item(&mut vec![1], 9);
    }

    #[test]
    #[should_panic(expected = "index out of bounds: the len is 1 but the index is 9")]
    fn an_item_in_a_variable() {
        let mut list = vec![1];
        let _item = &mut list[9];
    }

    #[test]
    #[should_panic(expected = "index out of bounds: the len is 2 but the index is 7")]
    fn an_item_that_is_used_sometimes() {
        let mut list = vec![1, 2];
        let item = item(&mut list, 7);
        if format!("{}", 1).is_empty() {
            *item = 3;
        }
        panic!("later");
    }

    #[test]
    fn refused() {
        let slots = || -> Slots<u32> { [(1, 5)].into_iter().collect() };
        assert_eq!(of_two(&mut slots(), &mut slots(), true), 605);
        let mut lists = ([1], [2]);
        of_lists(&mut lists.0, &mut lists.1);
        assert_eq!(lists, ([1], [3]));
        let a = b"x".to_vec();
        assert!(!same_place(&a, &a.clone()) && same_or_other(&a, b"y", b"x"));
    }
}
