//! Tables that have their memory in the arena of a storage.
use bald_input_storage::{ArenaAlloc, LinkStorage};
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;

#[derive(Clone, Copy)]
struct Name<'a> {
    text: &'a [u8],
    id: u32,
}

type Shard<'a> = HashTable<Name<'a>, ArenaAlloc>;

struct Shards<'a> {
    shards: Vec<Shard<'a>>,
}

/// Names share one of five hashes.
fn hash(name: &[u8]) -> u64 {
    name.iter().fold(0u64, |a, &b| a.wrapping_mul(31).wrapping_add(b as u64)) % 5
}

impl<'a> Shards<'a> {
    fn new(storage: &LinkStorage) -> Self {
        Self { shards: (0..3).map(|_| Shard::new_in(ArenaAlloc::new(storage))).collect() }
    }

    fn add(&mut self, text: &'a [u8], id: u32) -> u32 {
        let shard = &mut self.shards[text.len() % 3];
        match shard.entry(hash(text), |n| n.text == text, |n| hash(n.text)) {
            Entry::Occupied(found) => found.get().id,
            Entry::Vacant(free) => {
                free.insert(Name { text, id });
                id
            }
        }
    }

    fn find(&self, text: &[u8]) -> Option<u32> {
        self.shards[text.len() % 3].find(hash(text), |n| n.text == text).map(|n| n.id)
    }
}

// What an allocator from elsewhere does when it is given up is not known.
fn elsewhere(allocator: ArenaAlloc) -> usize {
    let table: HashTable<u32, ArenaAlloc> = HashTable::new_in(allocator);
    table.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_in_shards() {
        let storage = LinkStorage::new();
        let words = b"a bc def a gh bc ijk a lmno def pq rstu".to_vec();
        let mut shards = Shards::new(&storage);
        let ids: Vec<u32> = (0..).zip(words.split(|&b| b == b' ')).map(|(i, w)| shards.add(w, i)).collect();
        assert_eq!(ids, [0, 1, 2, 0, 4, 1, 6, 0, 8, 2, 10, 11]);
        assert_eq!(shards.find(b"lmno"), Some(8));
        assert_eq!(shards.find(b"lmn"), None);
        assert_eq!(shards.shards.iter().map(|s| s.len()).sum::<usize>(), 8);
    }

    #[test]
    fn with_room() {
        let storage = LinkStorage::new();
        let room = storage.slice(3, 1u32).len();
        let mut table: HashTable<(u64, u32), ArenaAlloc> = HashTable::with_capacity_in(room, ArenaAlloc::new(&storage));
        for i in 0..20u64 {
            table.insert_unique(i % 4, (i, i as u32 * 2), |row| row.0 % 4);
        }
        assert_eq!(table.find(3, |row| row.0 == 7), Some(&(7, 14)));
        assert!(table.find(3, |row| row.0 == 21).is_none());
        assert_eq!(table.len(), 20);
    }

    #[test]
    fn refused() {
        assert_eq!(elsewhere(ArenaAlloc::new(&LinkStorage::new())), 0);
    }
}
