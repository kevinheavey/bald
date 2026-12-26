use hashbrown::HashTable;
use std::hash::{BuildHasherDefault, Hasher};

pub mod keyed;

/// A hash of `name` that differs from process to process. Neither output nor
/// its order may depend on it, and nothing may store it.
#[inline]
pub fn hash_bytes(name: &[u8]) -> u64 {
    let mut hash = KeyedHasher::default();
    hash.write(name);
    hash.finish()
}

/// `FxHasher`, but for byte strings: anyone can write many with one Fx hash,
/// and so make a table a list. Theirs has a key drawn once per process.
/// Integers hash as they do there.
#[derive(Clone)]
pub struct KeyedHasher(rustc_hash::FxHasher, keyed::Keys);

impl Default for KeyedHasher {
    #[inline]
    fn default() -> Self {
        Self(rustc_hash::FxHasher::default(), keyed::Keys::get())
    }
}

impl Hasher for KeyedHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.0.write_u64(self.1.hash(bytes));
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.0.write_u8(i);
    }
    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.0.write_u16(i);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0.write_u32(i);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0.write_u64(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0.write_usize(i);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0.finish()
    }
}

/// `FxHashMap` for names. Each run iterates it in another order.
pub type KeyedMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<KeyedHasher>>;
/// `FxHashSet` for names. Each run iterates it in another order.
pub type KeyedSet<K> = std::collections::HashSet<K, BuildHasherDefault<KeyedHasher>>;

/// The lengths of a few names, to rule out most other names by length
/// before hashing them.
#[derive(Default)]
pub struct Lengths(Vec<u64>);
impl Lengths {
    pub fn of<'n>(names: impl IntoIterator<Item = &'n [u8]>) -> Self {
        let mut bits = Vec::new();
        for name in names {
            let (word, bit) = (name.len() / 64, name.len() % 64);
            if bits.len() <= word {
                bits.resize(word + 1, 0);
            }
            bits[word] |= 1 << bit;
        }
        Self(bits)
    }
    /// Whether one of the names has `name`'s length.
    pub fn admits(&self, name: &[u8]) -> bool {
        self.0.get(name.len() / 64).is_some_and(|word| word & (1 << (name.len() % 64)) != 0)
    }
}

pub trait NameEntry<Storage> {
    type Id: Copy;
    fn name<'a>(&'a self, storage: &'a Storage) -> &'a [u8];
    fn hash(&self, storage: &Storage) -> u64;
    fn id(&self) -> Self::Id;
}

#[inline]
pub fn find<E: NameEntry<S>, S>(table: &HashTable<E>, storage: &S, hash: u64, name: &[u8]) -> Option<E::Id> {
    table.find(hash, |entry| entry.name(storage) == name).map(NameEntry::id)
}

/// `hash` uses the caller's consistent name-hash convention. `insert` runs
/// only on a miss, allowing borrowed names to avoid allocations on hits.
/// It may reject ID exhaustion before changing storage. Cached entry hashes
/// are reused during table growth; equality always checks the original bytes.
#[inline]
pub fn intern<E: NameEntry<S>, S, N: AsRef<[u8]>>(
    table: &mut HashTable<E>,
    storage: &mut S,
    hash: u64,
    name: N,
    insert: impl FnOnce(&mut S, N, usize) -> Option<E>,
) -> Option<E::Id> {
    if let Some(id) = find(table, storage, hash, name.as_ref()) {
        return Some(id);
    }
    let entry = insert(storage, name, table.len())?;
    let id = entry.id();
    table.insert_unique(hash, entry, |entry| entry.hash(storage));
    Some(id)
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Entry {
        name: Vec<u8>,
        id: usize,
    }
    impl NameEntry<()> for Entry {
        type Id = usize;
        fn name<'a>(&'a self, _: &'a ()) -> &'a [u8] {
            &self.name
        }
        fn hash(&self, _: &()) -> u64 {
            7
        }
        fn id(&self) -> usize {
            self.id
        }
    }

    #[test]
    fn collisions_growth_hits_and_rejected_insertions() {
        let mut table = HashTable::new();
        for id in 0..300usize {
            let name = id.to_le_bytes();
            assert_eq!(
                intern(&mut table, &mut (), 7, &name, |_, name, id| { Some(Entry { name: name.to_vec(), id }) }),
                Some(id)
            );
        }
        for id in 0..300usize {
            assert_eq!(
                intern(&mut table, &mut (), 7, id.to_le_bytes(), |_, _, _| {
                    panic!("an existing name must not allocate or consume an ID")
                }),
                Some(id)
            );
        }
        assert_eq!(intern(&mut table, &mut (), 7, b"new", |_, _, _| None), None);
        assert_eq!(table.len(), 300);
        assert_eq!(find(&table, &(), 7, b"new"), None);
    }
}
