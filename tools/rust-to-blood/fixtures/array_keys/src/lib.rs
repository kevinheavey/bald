//! Trees whose keys are arrays, which Blood doesn't order.
use std::collections::{BTreeMap, BTreeSet};

pub type Entries = BTreeMap<[u8; 4], Vec<u8>>;

#[derive(Default)]
pub struct Store {
    pub next: Entries,
    pub seen: BTreeSet<[i32; 2]>,
}

impl Store {
    pub fn keep(&mut self, key: [u8; 4], bytes: &[u8]) -> bool {
        if self.next.contains_key(&key) {
            return false;
        }
        self.next.insert(key, bytes.to_vec());
        true
    }
    pub fn load(&self, key: &[u8; 4]) -> Option<&Vec<u8>> {
        self.next.get(key)
    }
    pub fn total(&self) -> usize {
        self.next.values().map(|bytes| bytes.len()).sum()
    }
    pub fn swap(&mut self, key: [u8; 4], bytes: Vec<u8>) -> Option<Vec<u8>> {
        self.next.insert(key, bytes)
    }
}

pub fn listed(store: &Store) -> Vec<([u8; 4], usize)> {
    store.next.iter().map(|(key, bytes)| (*key, bytes.len())).collect()
}
pub fn looped(store: &Store) -> Vec<u8> {
    let mut all = Vec::new();
    for (key, bytes) in &store.next {
        all.extend_from_slice(key);
        all.extend_from_slice(bytes);
    }
    all
}
pub fn collected(keys: &[[u8; 4]]) -> Entries {
    keys.iter().enumerate().map(|(i, key)| (*key, vec![i as u8])).collect()
}
pub fn unique(pairs: &[[i32; 2]]) -> Vec<[i32; 2]> {
    let set: BTreeSet<[i32; 2]> = pairs.iter().copied().collect();
    set.into_iter().collect()
}
pub fn in_a_loop(count: u8) -> BTreeMap<[u8; 4], u32> {
    let mut sums = BTreeMap::new();
    for i in 0..count {
        let key = [i % 3, 255 - i, 0, i];
        sums.insert(key, u32::from(i));
        sums.insert([0; 4], 7);
    }
    sums
}

// These are refused.
pub fn lowest(store: &Store) -> Option<[u8; 4]> {
    store.next.first_key_value().map(|(key, _)| *key)
}
pub fn entered(sums: &mut BTreeMap<[u8; 4], u32>, key: [u8; 4]) {
    *sums.entry(key).or_insert(0) += 1;
}
pub fn after(store: &Store, key: [u8; 4]) -> usize {
    store.next.range(key..).count()
}
pub fn printed(store: &Store) -> String {
    format!("{:?}", store.next)
}

#[cfg(test)]
mod tests {
    use super::*;
    const KEYS: [[u8; 4]; 5] = [[3, 0, 0, 1], [1, 200, 0, 0], [1, 100, 9, 9], [255, 0, 0, 0], [1, 100, 9, 8]];

    #[test]
    fn keys_are_ordered_from_the_first_item() {
        let mut store = Store::default();
        for (i, key) in KEYS.iter().enumerate() {
            assert!(store.keep(*key, &vec![i as u8; i]));
            assert!(!store.keep(*key, b"again"));
        }
        assert_eq!(
            listed(&store),
            [([1, 100, 9, 8], 4), ([1, 100, 9, 9], 2), ([1, 200, 0, 0], 1), ([3, 0, 0, 1], 0), ([255, 0, 0, 0], 3)]
        );
        assert_eq!(looped(&store)[..9], [1, 100, 9, 8, 4, 4, 4, 4, 1]);
        assert_eq!((store.total(), store.next.len(), store.next.is_empty()), (10, 5, false));
        assert_eq!(store.load(&[1, 100, 9, 9]).map(|b| b.len()), Some(2));
        assert!(store.load(&[1, 100, 9, 0]).is_none());
        assert_eq!(store.swap([3, 0, 0, 1], vec![6]), Some(vec![]));
        assert_eq!(store.swap([0; 4], vec![6]), None);
        assert_eq!(store.next.remove(&[3, 0, 0, 1]), Some(vec![6]));
        assert_eq!(store.next.keys().copied().collect::<Vec<_>>()[0], [0; 4]);
        let keys: Vec<[u8; 4]> = store.next.keys().copied().collect();
        assert_eq!(keys.len(), 5);
        store.next.clear();
        assert!(store.next.is_empty());
    }
    #[test]
    fn signed_items_and_equal_keys() {
        assert_eq!(unique(&[[2, -1], [-5, 9], [2, -7], [2, -1]]), [[-5, 9], [2, -7], [2, -1]]);
        let mut store = Store::default();
        assert!(store.seen.insert([1, -1]) && !store.seen.insert([1, -1]));
        assert!(store.seen.contains(&[1, -1]) && !store.seen.contains(&[1, 1]));
        assert!(store.seen.remove(&[1, -1]) && !store.seen.remove(&[1, -1]));
        // The last of two equal keys keeps its value.
        let made = collected(&[[1; 4], [0; 4], [1; 4]]);
        assert_eq!((made.len(), made[&[1; 4]][0]), (2, 2));
        let sums = in_a_loop(5);
        assert_eq!((sums.len(), sums[&[1, 254, 0, 1]], sums[&[0; 4]]), (6, 1, 7));
    }
}
