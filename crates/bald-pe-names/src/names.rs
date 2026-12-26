use bald_name_table::hash_slice as hash;
use hashbrown::HashTable;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

const SHARDS: usize = 32;
#[derive(Clone, Copy)]
struct Entry<'a, V> {
    hash: u64,
    name: &'a [u8],
    value: V,
    /// Not removed: only iteration reads this, as the table holds live entries.
    live: bool,
}
/// No ID, or no position.
pub const NONE: u32 = u32::MAX;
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
        let found = self.table.find(hash, |&at| {
            let entry = &entries[at as usize];
            entry.hash == hash && entry.name == name
        });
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
/// A definition of a name for `from_groups_with_ids`.
#[derive(Clone, Copy)]
pub struct IdItem<'a, V> {
    /// The name; one with an ID may be left empty, as the table has it.
    pub name: &'a [u8],
    /// The name's ID in the link's name table, or `NONE` if not known.
    pub id: u32,
    pub value: V,
}
/// A name by its ID in the link's name table, for one that it has: which
/// reads no name, and compares none.
#[derive(Clone, Copy)]
pub enum Key<'a> {
    Id(u32),
    Name(&'a [u8]),
}
impl<'a> Key<'a> {
    /// What stands for it in a shard: no name for an ID, whose hash is its own.
    fn parts(self) -> (&'a [u8], u64) {
        match self {
            Self::Id(id) => (b"", (u64::from(id) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
            Self::Name(name) => (name, hash(name)),
        }
    }
}
pub struct NameMap<'a, V> {
    /// The names no name table holds: all, for a map built without one.
    shards: Vec<Shard<'a, V>>,
    ids: Option<Ids<'a, V>>,
}
/// The names the link's name table holds, found by their IDs there without
/// hashing or comparing them.
struct Ids<'a, V> {
    names: &'a (dyn bald_coff::SymbolNames + 'a),
    /// Each ID's position in `items`, or `NONE`.
    at: Vec<AtomicU32>,
    /// Those whose ID is `NONE` are not live.
    items: Vec<IdItem<'a, V>>,
}
impl<'a, V> Ids<'a, V> {
    fn position(&self, id: usize) -> Option<usize> {
        self.at.get(id).map(|at| at.load(Relaxed)).filter(|&at| at != NONE).map(|at| at as usize)
    }
    /// Add the first definition of `name`, whose ID is `id`.
    fn push(&mut self, id: usize, name: &'a [u8], value: V) {
        let at = u32::try_from(self.items.len()).expect("fewer than 2^32 definitions");
        *self.at[id].get_mut() = at;
        self.items.push(IdItem { name, id: id as u32, value });
    }
}
fn shard(hash: u64) -> usize {
    (hash >> 59) as usize
}
impl<'a, V: Copy + Send + Sync> NameMap<'a, V> {
    pub fn from_groups(par: &bald_par::Par, groups: &[Vec<(&'a [u8], V)>], merge: impl Fn(&mut V, V) + Sync) -> Self {
        Self::build(par, groups, merge, hash)
    }
    /// [`Self::from_groups`] by keys, which only `get_mut_keyed` finds again.
    pub fn from_keyed(par: &bald_par::Par, groups: &[Vec<(Key<'a>, V)>], merge: impl Fn(&mut V, V) + Sync) -> Self {
        Self::build_with(par, groups, merge, |&(key, value)| {
            let (name, hash) = key.parts();
            (name, hash, value)
        })
    }
    pub fn get_mut_keyed(&mut self, key: Key<'a>) -> Option<&mut V> {
        let (name, hash) = key.parts();
        let index = shard(hash) & (self.shards.len() - 1);
        let shard = &mut self.shards[index];
        shard.find(hash, name).map(|at| &mut shard.entries[at].value)
    }
    /// Each name's first definition in `groups`, by its name alone.
    pub fn from_named(par: &bald_par::Par, groups: &[&[IdItem<'a, V>]]) -> Self {
        Self::build_with(par, groups, |_, _| {}, |item| (item.name, hash(item.name), item.value))
    }
    /// Each name's first definition in `groups`, for a link with a name
    /// table: a name that `names` holds is found by its ID (`get_at`).
    pub fn from_groups_with_ids(
        par: &bald_par::Par,
        groups: Vec<Vec<IdItem<'a, V>>>,
        names: &'a (dyn bald_coff::SymbolNames + 'a),
    ) -> Self {
        Self::from_groups_merging(par, groups, names, |_, _| {})
    }
    /// [`Self::from_groups_with_ids`] of names that each occur once, those
    /// of the table with their IDs.
    pub fn from_distinct(
        par: &bald_par::Par,
        groups: Vec<Vec<IdItem<'a, V>>>,
        names: &'a (dyn bald_coff::SymbolNames + 'a),
    ) -> Self {
        let counts: Vec<usize> = groups.iter().map(Vec::len).collect();
        Self::from_distinct_runs(par, par.into_iter(groups).map(Vec::into_iter), &counts, names)
    }
    /// [`Self::from_distinct`] of the names in `runs`, of `counts` each, which
    /// go where they stay: a large link has megabytes of them.
    pub fn from_distinct_runs(
        par: &bald_par::Par,
        runs: impl IndexedParallelIterator<Item: Iterator<Item = IdItem<'a, V>>>,
        counts: &[usize],
        names: &'a (dyn bald_coff::SymbolNames + 'a),
    ) -> Self {
        use bald_parallel_write::{Exactly, runs::ordered};
        let mut starts = vec![0];
        counts.iter().for_each(|count| starts.push(starts[starts.len() - 1] + count));
        let count = starts[counts.len()];
        assert!(count < NONE as usize, "fewer than 2^32 definitions");
        // Room for the names defined after the map is built (aliases).
        let mut items = Vec::with_capacity(count + count / 16);
        let start = |run: usize| starts[run];
        let runs = runs.zip(par.iter(counts)).map(|(run, &count)| Exactly(run, count));
        par.extend(&mut items, ordered(runs, &start));
        let at: Vec<AtomicU32> =
            par.into_iter(0..names.count()).with_min_len(1 << 14).map(|_| AtomicU32::new(NONE)).collect();
        let others: Vec<(&[u8], V)> = (par.iter(&items).enumerate())
            .filter_map(|(position, item)| match at.get(item.id as usize) {
                Some(at) => {
                    let before = at.swap(position as u32, Relaxed);
                    debug_assert_eq!(before, NONE, "a name occurs twice");
                    None
                }
                None => Some((item.name, item.value)),
            })
            .collect();
        let mut map = Self::from_groups(par, &[others], |_, _| {});
        map.ids = Some(Ids { names, at, items });
        map
    }
    /// `from_groups_with_ids`, merging each later definition of a name into
    /// the first, in order.
    pub fn from_groups_merging(
        par: &bald_par::Par,
        groups: Vec<Vec<IdItem<'a, V>>>,
        names: &'a (dyn bald_coff::SymbolNames + 'a),
        merge: impl Fn(&mut V, V) + Sync,
    ) -> Self {
        const CHUNK: usize = 4096;
        let count: usize = groups.iter().map(Vec::len).sum();
        assert!(count < NONE as usize, "fewer than 2^32 definitions");
        // Room for the names defined after the map is built (aliases).
        let mut items = bald_parallel_write::par_flatten_with_capacity(par, groups, count + count / 16);
        let at: Vec<AtomicU32> = par.into_iter(0..names.count()).map(|_| AtomicU32::new(NONE)).collect();
        // The first definition's position is the least.
        let others: Vec<Vec<(&[u8], V)>> = par
            .chunks_mut(&mut items, CHUNK)
            .enumerate()
            .map(|(chunk, items)| {
                let mut others = Vec::new();
                for (index, item) in items.iter_mut().enumerate() {
                    if item.id == NONE {
                        item.id = names.lookup(item.name).map_or(NONE, |id| id as u32);
                    }
                    match at.get(item.id as usize) {
                        Some(at) => _ = at.fetch_min((chunk * CHUNK + index) as u32, Relaxed),
                        None => others.push((item.name, item.value)),
                    }
                }
                others
            })
            .collect();
        // Few names have another definition.
        let repeats: Vec<(u32, V)> = par
            .chunks_mut(&mut items, CHUNK)
            .enumerate()
            .flat_map_iter(|(chunk, items)| {
                let mut repeats = Vec::new();
                for (index, item) in items.iter_mut().enumerate() {
                    let Some(at) = at.get(item.id as usize).map(|at| at.load(Relaxed)) else { continue };
                    if at as usize != chunk * CHUNK + index {
                        repeats.push((at, item.value));
                        item.id = NONE;
                    }
                }
                repeats
            })
            .collect();
        for (at, value) in repeats {
            merge(&mut items[at as usize].value, value);
        }
        let mut map = Self::from_groups(par, &others, merge);
        map.ids = Some(Ids { names, at, items });
        map
    }
    fn name_of(&self, item: &IdItem<'a, V>) -> &'a [u8] {
        let table = self.ids.as_ref().map(|ids| ids.names).filter(|_| item.name.is_empty());
        table.and_then(|names| names.name(item.id as usize)).unwrap_or(item.name)
    }
    fn items(&self) -> &[IdItem<'a, V>] {
        self.ids.as_ref().map_or(&[], |ids| &ids.items)
    }
    /// The identity of the name table whose IDs `get_at` takes, if any.
    pub fn id_table(&self) -> Option<u64> {
        self.ids.as_ref().map(|ids| ids.names.table())
    }
    /// `get(name)`, by `id`, `name`'s ID in the `id_table`, where given.
    /// Reading a symbol's name is most of the cost, so it is asked for only
    /// without one.
    pub fn get_at<'n>(&self, id: Option<usize>, name: impl FnOnce() -> &'n [u8]) -> Option<&V> {
        match (&self.ids, id) {
            (Some(ids), Some(id)) => ids.position(id).map(|at| &ids.items[at].value),
            _ => self.get(name()),
        }
    }
    /// Looks up the names of `object`'s symbols, given each symbol's index and
    /// name: by the name's ID where the link recorded one.
    pub fn of_object<'s>(
        &'s self,
        object: &'s bald_coff::CoffObject<'_>,
    ) -> impl Fn(usize, &[u8]) -> Option<&'s V> + use<'s, 'a, V> {
        let ids = self.id_table().and_then(|table| object.name_ids(table));
        move |at, name| {
            let id = ids.and_then(|ids| ids.get(at)).filter(|&&id| id != NONE);
            self.get_at(id.map(|&id| id as usize), || name)
        }
    }
    fn build(
        par: &bald_par::Par,
        groups: &[Vec<(&'a [u8], V)>],
        merge: impl Fn(&mut V, V) + Sync,
        hash: impl Fn(&[u8]) -> u64 + Sync,
    ) -> Self {
        Self::build_with(par, groups, merge, |&(name, value)| (name, hash(name), value))
    }
    fn build_with<T: Sync>(
        par: &bald_par::Par,
        groups: &[impl std::ops::Deref<Target = [T]> + Sync],
        merge: impl Fn(&mut V, V) + Sync,
        key: impl Fn(&T) -> (&'a [u8], u64, V) + Sync,
    ) -> Self {
        let count: usize = groups.iter().map(|group| group.len()).sum();
        if count < 16384 || rayon::current_num_threads() == 1 {
            let mut shard = Shard::with_capacity(count);
            let mut enter = |(name, hash, value)| match shard.find(hash, name) {
                Some(at) => merge(&mut shard.entries[at].value, value),
                None => shard.push(Entry { hash, name, value, live: true }),
            };
            let items = groups.iter().flat_map(|group| group.iter());
            if count < 512 || rayon::current_num_threads() == 1 {
                items.map(key).for_each(enter);
            } else {
                // Reading the names, from all over the inputs, is most of it.
                let items: Vec<&T> = items.collect();
                let keyed: Vec<_> = par.iter(&items).with_min_len(64).map(|item| key(item)).collect();
                keyed.into_iter().for_each(&mut enter);
            }
            return Self { shards: vec![shard], ids: None };
        }
        Self::build_in(par, groups, merge, key)
    }
    fn build_in<T: Sync>(
        par: &bald_par::Par,
        groups: &[impl std::ops::Deref<Target = [T]> + Sync],
        merge: impl Fn(&mut V, V) + Sync,
        key: impl Fn(&T) -> (&'a [u8], u64, V) + Sync,
    ) -> Self {
        let shards = SHARDS;
        // Coarse indexed batches limit temporary allocations, and retain object
        // and symbol order within each shard without a global sort or lock.
        let slices: Vec<&[T]> = groups.iter().flat_map(|group| group.chunks(4096)).collect();
        let batch = slices.len().div_ceil(4 * rayon::current_num_threads()).clamp(1, 64);
        let batches: Vec<_> = par
            .chunks(&slices, batch)
            .map(|batch| {
                // Start near the expected per-shard size instead of growing
                // every bucket from zero. Skewed hashes still grow normally.
                let capacity = batch.iter().map(|slice| slice.len()).sum::<usize>().div_ceil(shards);
                let mut buckets: [Vec<Entry<'a, V>>; SHARDS] = std::array::from_fn(|_| Vec::with_capacity(capacity));
                for group in batch {
                    for item in *group {
                        let (name, hash, value) = key(item);
                        buckets[shard(hash) & (shards - 1)].push(Entry { hash, name, value, live: true });
                    }
                }
                buckets
            })
            .collect();
        // By shard, so that each shard's buckets are freed once it is built.
        let mut buckets: Vec<Vec<Vec<Entry<'a, V>>>> = (0..shards).map(|_| Vec::with_capacity(batches.len())).collect();
        for batch in batches {
            buckets.iter_mut().zip(batch).for_each(|(shard, bucket)| shard.push(bucket));
        }
        let shards = par
            .into_iter(buckets)
            .map(|buckets| {
                let mut shard = Shard::with_capacity(buckets.iter().map(Vec::len).sum());
                for bucket in buckets {
                    for entry in bucket {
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
                        shard.push(Entry { hash: entry.hash, name: entry.name, value, live: true });
                    }
                }
                shard
            })
            .collect();
        // The others keep their IDs, but not their positions.
        let ids = self.ids.map(|Ids { names, at, items }| {
            let groups = par
                .chunks(&items, 4096)
                .map(|items| {
                    let live = items.iter().filter(|item| item.id != NONE);
                    live.filter_map(|item| Some(IdItem { name: item.name, id: item.id, value: map(item.value)? }))
                        .collect()
                })
                .collect();
            let items: Vec<IdItem<'a, T>> = bald_parallel_write::par_flatten(par, groups);
            par.iter(&at).for_each(|at| at.store(NONE, Relaxed));
            par.iter(&items)
                .enumerate()
                .for_each(|(position, item)| at[item.id as usize].store(position as u32, Relaxed));
            Ids { names, at, items }
        });
        NameMap { shards, ids }
    }

    pub fn get(&self, name: &[u8]) -> Option<&V> {
        if let Some(ids) = &self.ids
            && let Some(id) = ids.names.lookup(name)
        {
            return ids.position(id).map(|at| &ids.items[at].value);
        }
        self.get_hashed(name, hash(name))
    }
    fn get_hashed(&self, name: &[u8], hash: u64) -> Option<&V> {
        let shard = &self.shards[shard(hash) & (self.shards.len() - 1)];
        shard.find(hash, name).map(|at| &shard.entries[at].value)
    }
    pub fn len(&self) -> usize {
        self.shards.iter().map(|shard| shard.table.len()).sum::<usize>()
            + self.items().iter().filter(|item| item.id != NONE).count()
    }
    /// Whether [`Self::len`] is less than `count`, without counting further.
    pub fn is_shorter_than(&self, count: usize) -> bool {
        self.entries().take(count).count() < count
    }
    pub fn is_empty(&self) -> bool {
        self.entries().next().is_none()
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
        if let Some(ids) = &mut self.ids
            && let Some(id) = ids.names.lookup(name)
        {
            let at = ids.position(id)?;
            *ids.at[id].get_mut() = NONE;
            ids.items[at].id = NONE;
            return Some(ids.items[at].value);
        }
        let hash = hash(name);
        let index = shard(hash) & (self.shards.len() - 1);
        let Shard { table, entries } = &mut self.shards[index];
        let found = table.find_entry(hash, |&at| entries[at as usize].name == name);
        let entry = &mut entries[found.ok()?.remove().0 as usize];
        entry.live = false;
        Some(entry.value)
    }
    /// `name`'s ID in the `id_table`, if that has one.
    pub fn id_of(&self, name: &[u8]) -> Option<usize> {
        self.ids.as_ref()?.names.lookup(name)
    }
    /// The name table whose IDs `get_at` takes, if any.
    pub fn name_table(&self) -> bald_coff::Names<'a> {
        self.ids.as_ref().map(|ids| ids.names)
    }
    /// `insert_if_absent_at` of each of `found`, in order.
    pub fn insert_absent(&mut self, par: &bald_par::Par, found: Vec<(Option<usize>, &'a [u8], V)>) {
        if let Some(Ids { at, items, .. }) = &mut self.ids {
            let before = items.len();
            assert!(before + found.len() < NONE as usize, "fewer than 2^32 definitions");
            let with_ids =
                par.iter(&found).filter_map(|&(id, name, value)| Some(IdItem { name, id: id? as u32, value }));
            par.extend(items, with_ids);
            // The first counts, and one there before comes before all.
            par.iter(&items[before..]).enumerate().for_each(|(index, item)| {
                at[item.id as usize].fetch_min((before + index) as u32, Relaxed);
            });
            par.iter_mut(&mut items[before..]).enumerate().for_each(|(index, item)| {
                if at[item.id as usize].load(Relaxed) as usize != before + index {
                    item.id = NONE;
                }
            });
        }
        let known = self.ids.is_some();
        for (_, name, value) in found.into_iter().filter(|(id, ..)| !known || id.is_none()) {
            self.insert_if_absent_at(None, name, value);
        }
    }
    /// `insert_if_absent`, by `id`, what `id_of` gives for `name`.
    pub fn insert_if_absent_at(&mut self, id: Option<usize>, name: &'a [u8], value: V) {
        match (&mut self.ids, id) {
            (Some(ids), Some(id)) => {
                if ids.position(id).is_none() {
                    ids.push(id, name, value);
                }
            }
            _ => self.insert_if_absent(name, value),
        }
    }
    fn insert_with<const REPLACE: bool>(&mut self, name: &'a [u8], value: V) {
        if let Some(ids) = &mut self.ids
            && let Some(id) = ids.names.lookup(name)
        {
            match ids.position(id) {
                Some(at) if REPLACE => ids.items[at].value = value,
                Some(_) => {}
                None => ids.push(id, name, value),
            }
            return;
        }
        let hash = hash(name);
        let index = shard(hash) & (self.shards.len() - 1);
        let shard = &mut self.shards[index];
        match shard.find(hash, name) {
            Some(at) => {
                if REPLACE {
                    shard.entries[at].value = value;
                }
            }
            None => shard.push(Entry { hash, name, value, live: true }),
        }
    }
    pub fn par_values(&self, par: &bald_par::Par) -> impl ParallelIterator<Item = &V> {
        self.par_iter(par).map(|(_, value)| value)
    }
    /// Every name with its value, in no particular order.
    pub fn par_iter(&self, par: &bald_par::Par) -> impl ParallelIterator<Item = (&'a [u8], &V)> {
        (par.iter(&self.shards).flat_map_iter(|shard| shard.live().map(|entry| (entry.name, &entry.value))))
            .chain(par.iter(self.items()).filter(|item| item.id != NONE).map(|item| (self.name_of(item), &item.value)))
    }
    /// Every name with its value, without entering the worker pool.
    pub fn entries(&self) -> impl Iterator<Item = (&'a [u8], &V)> {
        (self.shards.iter().flat_map(|shard| shard.live().map(|entry| (entry.name, &entry.value))))
            .chain(self.items().iter().filter(|item| item.id != NONE).map(|item| (self.name_of(item), &item.value)))
    }
    /// Change every value.
    pub fn for_each_value(&mut self, par: &bald_par::Par, change: impl Fn(&mut V) + Sync) {
        for shard in &mut self.shards {
            shard.entries.iter_mut().filter(|entry| entry.live).for_each(|entry| change(&mut entry.value));
        }
        if let Some(ids) = &mut self.ids {
            let live = par.iter_mut(&mut ids.items).with_min_len(4096).filter(|item| item.id != NONE);
            live.for_each(|item| change(&mut item.value));
        }
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        let items = self.ids.iter_mut().flat_map(|ids| &mut ids.items);
        (self.shards.iter_mut())
            .flat_map(|shard| shard.entries.iter_mut().filter(|entry| entry.live).map(|entry| &mut entry.value))
            .chain(items.filter(|item| item.id != NONE).map(|item| &mut item.value))
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.entries().map(|(_, value)| value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
