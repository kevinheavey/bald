use bald_name_table::hash_slice as hash;
use hashbrown::HashTable;
use rayon::prelude::*;

const SHARDS: usize = 32;
#[derive(Clone, Copy)]
struct Entry<'a, V> {
    hash: u64,
    name: &'a [u8],
    value: V,
    /// Not removed: only iteration reads this, as the table holds live entries.
    live: bool,
    /// The name's ID in the map's name table (`NONE` without one).
    id: u32,
}
const NONE: u32 = u32::MAX;
/// Position bits of a packed entry location; the shard is above them.
const POSITION: u32 = 27;
/// A shard's entries stay where they were added; its table holds the
/// positions of the live ones.
struct Shard<'a, V> {
    table: HashTable<u32>,
    entries: Vec<Entry<'a, V>>,
}
impl<'a, V> Shard<'a, V> {
    fn with_capacity(capacity: usize) -> Self {
        // Room for the names defined after a map is built (aliases): full, each
        // shard's first copied all its entries, 27 ms of Debug Clang's link.
        let entries = Vec::with_capacity(capacity + capacity / 16);
        Self { table: HashTable::with_capacity(capacity), entries }
    }
    fn find(&self, hash: u64, name: &[u8]) -> Option<usize> {
        let entries = &self.entries;
        let found = self.table.find(hash, |&at| entries[at as usize].name == name);
        found.map(|&at| at as usize)
    }
    fn push(&mut self, entry: Entry<'a, V>) {
        let at = u32::try_from(self.entries.len()).expect("fewer than 2^32 names per shard");
        let hash = entry.hash;
        self.entries.push(entry);
        let entries = &self.entries;
        self.table.insert_unique(hash, at, |&at| entries[at as usize].hash);
    }
    fn live(&self) -> impl Iterator<Item = &Entry<'a, V>> {
        self.entries.iter().filter(|entry| entry.live)
    }
}
/// A name, its ID in the link's name table where known, and its value.
pub type IdItem<'a, V> = (&'a [u8], Option<u32>, V);
pub struct NameMap<'a, V> {
    shards: Vec<Shard<'a, V>>,
    ids: Option<Ids<'a>>,
}
/// Each name ID's entry, for a map built from the link's name table: every
/// live entry whose name the table holds is here.
struct Ids<'a> {
    names: &'a (dyn bald_coff::SymbolNames + 'a),
    at: Vec<u32>,
}
fn shard(hash: u64) -> usize {
    (hash >> 59) as usize
}
impl<'a, V: Copy + Send + Sync> NameMap<'a, V> {
    pub fn from_groups(par: &bald_par::Par, groups: &[Vec<(&'a [u8], V)>], merge: impl Fn(&mut V, V) + Sync) -> Self {
        Self::build(par, groups, merge, hash)
    }
    /// `from_groups` for definitions whose names `names`, the link's name
    /// table, may hold, each with its ID there where known: such a name is
    /// hashed by the table, and the map finds its entry by ID (`get_at`).
    pub fn from_groups_with_ids(
        par: &bald_par::Par,
        groups: &[Vec<IdItem<'a, V>>],
        names: &'a (dyn bald_coff::SymbolNames + 'a),
        merge: impl Fn(&mut V, V) + Sync,
    ) -> Self {
        let mut map = Self::build_with(par, groups, merge, |&(name, id, value)| {
            let id = id.map(|id| id as usize).or_else(|| names.lookup(name));
            let hash = id.and_then(|id| names.hash(id)).unwrap_or_else(|| hash(name));
            (name, hash, id.map_or(NONE, |id| id as u32), value)
        });
        let mut at = vec![NONE; names.count()];
        for (index, shard) in map.shards.iter().enumerate() {
            for (position, entry) in shard.entries.iter().enumerate() {
                if let Some(slot) = at.get_mut(entry.id as usize) {
                    *slot = ((index as u32) << POSITION) | position as u32;
                }
            }
        }
        map.ids = Some(Ids { names, at });
        map
    }
    /// The identity of the name table whose IDs `get_at` takes, if any.
    pub fn id_table(&self) -> Option<u64> {
        self.ids.as_ref().map(|ids| ids.names.table())
    }
    /// `get(name)`, by `id`, `name`'s ID in the `id_table`, where given.
    pub fn get_at(&self, id: Option<usize>, name: &[u8]) -> Option<&V> {
        match (&self.ids, id) {
            (Some(ids), Some(id)) => {
                let at = *ids.at.get(id)?;
                (at != NONE).then(|| {
                    &self.shards[(at >> POSITION) as usize].entries[(at & ((1 << POSITION) - 1)) as usize].value
                })
            }
            _ => self.get(name),
        }
    }
    fn build(
        par: &bald_par::Par,
        groups: &[Vec<(&'a [u8], V)>],
        merge: impl Fn(&mut V, V) + Sync,
        hash: impl Fn(&[u8]) -> u64 + Sync,
    ) -> Self {
        Self::build_with(par, groups, merge, |&(name, value)| (name, hash(name), NONE, value))
    }
    fn build_with<T: Sync>(
        par: &bald_par::Par,
        groups: &[Vec<T>],
        merge: impl Fn(&mut V, V) + Sync,
        key: impl Fn(&T) -> (&'a [u8], u64, u32, V) + Sync,
    ) -> Self {
        let count: usize = groups.iter().map(Vec::len).sum();
        if count < 16384 || rayon::current_num_threads() == 1 {
            let mut shard = Shard::with_capacity(count);
            for group in groups {
                for item in group {
                    let (name, hash, id, value) = key(item);
                    match shard.find(hash, name) {
                        Some(at) => merge(&mut shard.entries[at].value, value),
                        None => shard.push(Entry { hash, name, value, live: true, id }),
                    }
                }
            }
            return Self { shards: vec![shard], ids: None };
        }
        Self::build_in(par, groups, merge, key)
    }
    fn build_in<T: Sync>(
        par: &bald_par::Par,
        groups: &[Vec<T>],
        merge: impl Fn(&mut V, V) + Sync,
        key: impl Fn(&T) -> (&'a [u8], u64, u32, V) + Sync,
    ) -> Self {
        let shards = SHARDS;
        // Coarse indexed batches limit temporary allocations, and retain object
        // and symbol order within each shard without a global sort or lock.
        let batches: Vec<_> = par
            .chunks(groups, 64)
            .map(|batch| {
                // Start near the expected per-shard size instead of growing
                // every bucket from zero. Skewed hashes still grow normally.
                let capacity = batch.iter().map(Vec::len).sum::<usize>().div_ceil(shards);
                let mut buckets: [Vec<Entry<'a, V>>; SHARDS] = std::array::from_fn(|_| Vec::with_capacity(capacity));
                for group in batch {
                    for item in group {
                        let (name, hash, id, value) = key(item);
                        buckets[shard(hash) & (shards - 1)].push(Entry { hash, name, value, live: true, id });
                    }
                }
                buckets
            })
            .collect();
        let shards = par
            .into_iter(0..shards)
            .map(|index| {
                let capacity: usize = batches.iter().map(|batch| batch[index].len()).sum();
                let mut shard = Shard::with_capacity(capacity);
                for batch in &batches {
                    for &entry in &batch[index] {
                        match shard.find(entry.hash, entry.name) {
                            Some(at) => merge(&mut shard.entries[at].value, entry.value),
                            None => shard.push(entry),
                        }
                    }
                }
                shard
            })
            .collect();
        NameMap { shards, ids: None }
    }

    /// Reuse partitioning and cached name hashes when a later stage changes
    /// definition values. Each input key is already unique within its shard.
    pub fn filter_map<T: Copy + Send + Sync>(
        self,
        par: &bald_par::Par,
        map: impl Fn(V) -> Option<T> + Sync,
    ) -> NameMap<'a, T> {
        let shards = par
            .into_iter(self.shards)
            .map(|source| {
                let mut shard = Shard::with_capacity(source.table.len());
                for entry in source.live() {
                    if let Some(value) = map(entry.value) {
                        shard.push(Entry { hash: entry.hash, name: entry.name, value, live: true, id: entry.id });
                    }
                }
                shard
            })
            .collect();
        NameMap { shards, ids: None }
    }

    pub fn get(&self, name: &[u8]) -> Option<&V> {
        self.get_hashed(name, hash(name))
    }
    fn get_hashed(&self, name: &[u8], hash: u64) -> Option<&V> {
        let shard = &self.shards[shard(hash) & (self.shards.len() - 1)];
        shard.find(hash, name).map(|at| &shard.entries[at].value)
    }
    pub fn len(&self) -> usize {
        self.shards.iter().map(|shard| shard.table.len()).sum()
    }
    pub fn is_empty(&self) -> bool {
        self.shards.iter().all(|shard| shard.table.is_empty())
    }
    pub fn contains_key(&self, name: &[u8]) -> bool {
        self.get(name).is_some()
    }
    pub fn insert(&mut self, name: &'a [u8], value: V) {
        self.insert_with::<true>(name, value);
    }
    pub fn insert_if_absent(&mut self, name: &'a [u8], value: V) {
        self.insert_with::<false>(name, value);
    }
    /// Remove a section-backed binding superseded by a command-line absolute.
    pub fn remove(&mut self, name: &[u8]) -> Option<V> {
        let hash = hash(name);
        let index = shard(hash) & (self.shards.len() - 1);
        let Shard { table, entries } = &mut self.shards[index];
        let found = table.find_entry(hash, |&at| entries[at as usize].name == name);
        let entry = &mut entries[found.ok()?.remove().0 as usize];
        entry.live = false;
        if let Some(slot) = self.ids.as_mut().and_then(|ids| ids.at.get_mut(entry.id as usize)) {
            *slot = NONE;
        }
        Some(entry.value)
    }
    fn insert_with<const REPLACE: bool>(&mut self, name: &'a [u8], value: V) {
        let hash = hash(name);
        let index = shard(hash) & (self.shards.len() - 1);
        let shard = &mut self.shards[index];
        match shard.find(hash, name) {
            Some(at) => {
                if REPLACE {
                    shard.entries[at].value = value;
                }
            }
            None => {
                // A new name the table holds joins the ID index.
                let id = self.ids.as_ref().and_then(|ids| ids.names.lookup(name)).map_or(NONE, |id| id as u32);
                let position = shard.entries.len() as u32;
                shard.push(Entry { hash, name, value, live: true, id });
                if let Some(slot) = self.ids.as_mut().and_then(|ids| ids.at.get_mut(id as usize)) {
                    *slot = ((index as u32) << POSITION) | position;
                }
            }
        }
    }
    pub fn par_values(&self, par: &bald_par::Par) -> impl ParallelIterator<Item = &V> {
        par.iter(&self.shards).flat_map_iter(|shard| shard.live().map(|entry| &entry.value))
    }
    /// Every name with its value, in no particular order.
    pub fn par_iter(&self, par: &bald_par::Par) -> impl ParallelIterator<Item = (&'a [u8], &V)> {
        par.iter(&self.shards).flat_map_iter(|shard| shard.live().map(|entry| (entry.name, &entry.value)))
    }
    /// Every name with its value, without entering the worker pool.
    pub fn entries(&self) -> impl Iterator<Item = (&'a [u8], &V)> {
        self.shards.iter().flat_map(|shard| shard.live().map(|entry| (entry.name, &entry.value)))
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.shards
            .iter_mut()
            .flat_map(|shard| shard.entries.iter_mut().filter(|entry| entry.live).map(|entry| &mut entry.value))
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.shards.iter().flat_map(|shard| shard.live().map(|entry| &entry.value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn remapping_preserves_partition_lookup_and_filters_values() {
        for count in [0usize, 17, 17000] {
            let names: Vec<_> = (0..count).map(|i| format!("remapped-{i}").into_bytes()).collect();
            let groups = vec![names.iter().enumerate().map(|(i, name)| (name.as_slice(), i)).collect()];
            let mut mapped = bald_test_support_par::par(|par| {
                let original = NameMap::from_groups(par, &groups, |_, _| {});
                original.filter_map(par, |value| (value % 2 == 0).then_some(value as u64 * 3))
            });
            for (i, name) in names.iter().enumerate() {
                assert_eq!(mapped.get(name).copied(), (i % 2 == 0).then_some(i as u64 * 3));
            }
            assert_eq!(mapped.len(), count.div_ceil(2));
            mapped.insert(b"synthetic", 42);
            assert_eq!(mapped.get(b"synthetic"), Some(&42));
        }
    }

    struct Table(Vec<Vec<u8>>);
    impl bald_coff::SymbolNames for Table {
        fn table(&self) -> u64 {
            7
        }
        fn count(&self) -> usize {
            self.0.len()
        }
        fn lookup(&self, name: &[u8]) -> Option<usize> {
            self.0.iter().position(|known| known == name)
        }
        fn hash(&self, id: usize) -> Option<u64> {
            self.0.get(id).map(|name| hash(name))
        }
    }

    #[test]
    fn id_lookups_follow_inserts_and_removals() {
        let known: Vec<Vec<u8>> = (0..40).map(|i| format!("known-{i}").into_bytes()).collect();
        let table = Table(known.clone());
        let extra = b"not-in-table".to_vec();
        let groups = vec![
            (0..20).map(|i| (known[i].as_slice(), (i % 3 == 0).then_some(i as u32), i)).collect::<Vec<_>>(),
            vec![(known[5].as_slice(), Some(5), 99), (extra.as_slice(), None, 7)],
        ];
        let mut map = bald_test_support_par::par(|par| NameMap::from_groups_with_ids(par, &groups, &table, |_, _| {}));
        let agree = |map: &NameMap<'_, usize>| {
            for (id, name) in known.iter().enumerate() {
                assert_eq!(map.get_at(Some(id), name), map.get(name), "{id}");
            }
            assert_eq!(map.get_at(None, &extra), Some(&7));
        };
        agree(&map);
        map.insert(&known[30], 30);
        map.insert_if_absent(&known[3], 1000);
        map.insert(&known[4], 44);
        map.remove(&known[6]);
        agree(&map);
        assert_eq!(map.get_at(Some(4), &known[4]), Some(&44));
        assert_eq!(map.get_at(Some(6), &known[6]), None);
        assert_eq!(map.id_table(), Some(7));
    }

    #[test]
    fn late_synthetic_names_grow_tables_and_obey_replacement_policy() {
        let names: Vec<_> = (0..10000).map(|i| format!("late-{i}").into_bytes()).collect();
        let mut map = bald_test_support_par::par(|par| NameMap::from_groups(par, &[], |_: &mut usize, _| {}));
        assert!(map.is_empty());
        for (i, name) in names.iter().enumerate() {
            map.insert_if_absent(name, i);
            map.insert_if_absent(name, usize::MAX);
        }
        for (i, name) in names.iter().enumerate() {
            assert_eq!(map.get(name), Some(&i));
        }
        map.insert(&names[17], 23);
        assert_eq!(map.get(&names[17]), Some(&23));
        assert_eq!(map.len(), names.len());
        assert!(!map.contains_key(b"missing"));
    }

    #[test]
    fn ordered_merges_match_scalar_even_when_every_hash_collides() {
        let names: Vec<_> = (0..73).map(|i| format!("symbol-{i}").into_bytes()).collect();
        let groups: Vec<_> = (0..1777)
            .map(|i| {
                if i % 11 == 0 {
                    return Vec::new();
                }
                (0..17).map(|j| (names[(i * 11 + j * 5) % names.len()].as_slice(), (i * 17 + j) as u64)).collect()
            })
            .collect();
        let merge = |old: &mut u64, new: u64| {
            *old = old.wrapping_mul(37).wrapping_add(new);
        };
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                for count in [0, 3, groups.len()] {
                    let groups = &groups[..count];
                    let mut reference = rustc_hash::FxHashMap::default();
                    for group in groups {
                        for &(name, value) in group {
                            reference.entry(name).and_modify(|old| merge(old, value)).or_insert(value);
                        }
                    }
                    for collide in [false, true] {
                        let map = NameMap::build(par, groups, merge, |name| if collide { 0 } else { hash(name) });
                        for (name, expected) in &reference {
                            assert_eq!(map.get_hashed(name, if collide { 0 } else { hash(name) }), Some(expected));
                        }
                        assert_eq!(map.values().count(), reference.len());
                    }
                }
            });
        }
    }
}
