//! `hashbrown`'s own hasher, which picks one of several tables.
use hashbrown::{DefaultHashBuilder, HashMap};
use std::hash::BuildHasher;

#[derive(Clone, Default)]
pub struct Shards<'a> {
    hasher: DefaultHashBuilder,
    tables: Vec<HashMap<&'a str, u32>>,
}

impl<'a> Shards<'a> {
    fn new(count: usize) -> Self {
        let hasher = DefaultHashBuilder::default();
        Shards { hasher, tables: vec![HashMap::with_hasher(hasher); count] }
    }

    fn at(&self, key: &str) -> usize {
        (self.hasher.hash_one(key) >> 32) as usize & (self.tables.len() - 1)
    }

    fn insert(&mut self, key: &'a str, value: u32) -> Option<u32> {
        let at = self.at(key);
        self.tables[at].insert(key, value)
    }

    fn get(&self, key: &str) -> Option<u32> {
        self.tables[self.at(key)].get(key).copied()
    }
}

#[test]
fn shards() {
    for count in [1, 2, 64] {
        let mut shards = Shards::new(count);
        assert_eq!(shards.insert("a", 1), None);
        assert_eq!(shards.insert("b", 2), None);
        let old = shards.clone();
        assert_eq!(shards.insert("a", 3), Some(1));
        assert_eq!((shards.get("a"), shards.get("b"), shards.get("c")), (Some(3), Some(2), None));
        assert_eq!(old.get("a"), Some(1));
    }
    assert!(Shards::default().tables.is_empty());
}
