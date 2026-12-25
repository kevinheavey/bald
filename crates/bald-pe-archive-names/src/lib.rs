//! Archive symbol-name IDs, dense in first-interning order. The table is
//! sharded by hash so large batches (archive indexes, every eager object's
//! symbols) intern in parallel while assigning exactly the IDs that serial
//! interning in batch order would.

mod index;

use bald_parallel_write::{Exactly, runs};
use index::{AHEAD, Key, SHARD_BITS, Shard, Slot, shard};
use rayon::prelude::*;
use std::borrow::Cow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const SHARDS: usize = 1 << SHARD_BITS;
/// Smaller batches are not worth routing through the shards in parallel.
const PARALLEL_MIN: usize = 16 * 1024;
/// A running batch's entry, by the batch position of its first occurrence.
const PENDING_ID: u32 = 1 << 31;
/// Keep the spelling and its hash together from a miss to insertion.
struct Missing<'a> {
    name: Cow<'a, [u8]>,
    key: Key,
}
pub struct ArchiveNames<'a> {
    shards: Vec<Shard>,
    /// Each ID's name, by ID.
    names: Vec<Cow<'a, [u8]>>,
    count: usize,
    import_names: Vec<(usize, Cow<'a, [u8]>)>,
    table: u64,
    /// Each ID's name hash, by ID.
    hashes: Vec<u64>,
}
impl Default for ArchiveNames<'_> {
    fn default() -> Self {
        static TABLES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let table = TABLES.fetch_add(1, Ordering::Relaxed);
        let shards = (0..SHARDS).map(|_| Shard::default()).collect();
        Self { shards, names: Vec::new(), count: 0, import_names: Vec::new(), table, hashes: Vec::new() }
    }
}
impl bald_coff::SymbolNames for ArchiveNames<'_> {
    fn table(&self) -> u64 {
        self.table
    }
    fn count(&self) -> usize {
        self.count
    }
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        ArchiveNames::lookup(self, name)
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        ArchiveNames::name(self, id)
    }
}

impl<'a> ArchiveNames<'a> {
    pub fn symbol_count(&self) -> usize {
        self.count
    }
    /// Each ID's name hash (`bald_name_table::hash_slice`), by ID.
    pub fn hashes(&self) -> Vec<u64> {
        self.hashes.clone()
    }
    /// `id`'s name hash (`bald_name_table::hash_slice`).
    pub fn hash_of(&self, id: usize) -> Option<u64> {
        self.hashes.get(id).copied()
    }
    /// The name `id` stands for.
    pub fn name(&self, id: usize) -> Option<&[u8]> {
        self.names.get(id).map(|name| &**name)
    }
    /// This table's identity among the link's tables: objects record their
    /// symbols' IDs under it (`CoffObject::name_ids`).
    pub fn table(&self) -> u64 {
        self.table
    }
    /// What names are looked up by.
    pub fn key(name: &[u8]) -> Key {
        index::key(name)
    }
    /// Every interned name with its ID, in no particular order.
    pub fn iter(&self) -> impl Iterator<Item = (usize, &[u8])> {
        self.shards.iter().flat_map(|shard| shard.iter().map(|id| (id as usize, &*self.names[id as usize])))
    }
    /// [`Self::iter`], one shard at a time across threads.
    pub fn par_iter(&self, par: &bald_par::Par) -> impl rayon::iter::ParallelIterator<Item = (usize, &[u8])> {
        use rayon::iter::ParallelIterator as _;
        let names = &self.names;
        par.iter(&self.shards).flat_map_iter(move |shard| shard.iter().map(|id| (id as usize, &*names[id as usize])))
    }
    /// Import slot spellings, recorded as new names are inserted.
    pub fn import_names(&self) -> impl ExactSizeIterator<Item = (usize, &Cow<'a, [u8]>)> {
        self.import_names.iter().map(|(id, name)| (*id, name))
    }
    pub fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.lookup_key(Self::key(name))
    }
    pub fn lookup_key(&self, key: Key) -> Option<usize> {
        self.shards[shard(key)].find(key).map(|id| id as usize)
    }
    /// Calls `found` with each of `keys`, in order, and its ID: a lookup is
    /// mostly a wait for memory, which begins some names ahead.
    pub fn lookup_each(&self, keys: &[Key], mut found: impl FnMut(usize, Option<usize>)) {
        let fetch = |key: Key| self.shards[shard(key)].prefetch(key);
        keys.iter().take(AHEAD).for_each(|&key| fetch(key));
        for (at, &key) in keys.iter().enumerate() {
            if let Some(&next) = keys.get(at + AHEAD) {
                fetch(next);
            }
            found(at, self.lookup_key(key));
        }
    }
    pub fn intern(&mut self, name: &[u8]) -> usize {
        let key = Self::key(name);
        self.lookup_key(key).unwrap_or_else(|| self.insert_missing(Missing { name: Cow::Owned(name.to_vec()), key }))
    }
    pub fn intern_owned(&mut self, name: Vec<u8>) -> usize {
        self.intern_cow(Cow::Owned(name))
    }
    pub fn intern_cow(&mut self, name: Cow<'a, [u8]>) -> usize {
        let key = Self::key(&name);
        self.intern_keyed(name, key)
    }
    /// Intern `name`, whose key is `key`.
    pub fn intern_keyed(&mut self, name: Cow<'a, [u8]>, key: Key) -> usize {
        if let Some(id) = self.lookup_key(key) {
            return id;
        }
        self.insert_missing(Missing { name, key })
    }

    /// Each `__imp_` name's bare spelling and slot, as `(public, slot)` pairs, given
    /// some `__imp_` IDs' bare IDs (`usize::MAX`: unknown).
    ///
    /// Hold exclusive access for the entire batch, including the parallel
    /// read phase. Distinct import names have distinct bare spellings.
    pub fn import_aliases(&mut self, par: &bald_par::Par, bare_of: &[usize]) -> Vec<(usize, usize)> {
        let imports = self.import_names().collect::<Vec<_>>();
        let looked: Vec<_> = par
            .into_iter(imports)
            .map(|(slot, name)| {
                if let Some(&bare) = bare_of.get(slot).filter(|&&bare| bare != usize::MAX) {
                    return (slot, Ok(bare));
                }
                let public = &name[6..];
                let key = Self::key(public);
                let id = self.lookup_key(key).ok_or_else(|| Missing {
                    name: match name {
                        Cow::Borrowed(bytes) => Cow::Borrowed(&bytes[6..]),
                        Cow::Owned(_) => Cow::Owned(public.to_vec()),
                    },
                    key,
                });
                (slot, id)
            })
            .collect();
        let mut aliases = Vec::with_capacity(looked.len());
        let mut missing = Vec::new();
        for (slot, found) in looked {
            match found {
                Ok(public) => aliases.push((public, slot)),
                Err(public) => missing.push((slot, public)),
            }
        }
        for (slot, public) in missing {
            aliases.push((self.insert_missing(public), slot));
        }
        aliases
    }

    #[inline]
    fn insert_missing(&mut self, Missing { name, key }: Missing<'a>) -> usize {
        let id = self.count;
        let stored = u32::try_from(id).ok().filter(|&id| id < PENDING_ID).expect("fewer than 2^31 symbol names");
        self.count += 1;
        self.hashes.push(bald_name_table::hash_slice(&name));
        if name.starts_with(b"__imp_") {
            self.record_import_name(id, name.clone());
        }
        self.names.push(name);
        self.shards[shard(key)].insert(key, stored);
        id
    }

    #[cold]
    #[inline(never)]
    fn record_import_name(&mut self, id: usize, name: Cow<'a, [u8]>) {
        self.import_names.push((id, name));
    }

    /// Intern `names` in order: the result, and every ID assigned, equals
    /// interning each name serially.
    pub fn intern_all(&mut self, par: &bald_par::Par, names: Vec<Cow<'a, [u8]>>) -> Vec<usize> {
        let fits = (self.count.checked_add(names.len())).is_some_and(|end| end < PENDING_ID as usize);
        if names.len() < PARALLEL_MIN || !fits {
            return names.into_iter().map(|name| self.intern_cow(name)).collect();
        }
        if rayon::current_num_threads() == 1 {
            // One worker: each shard reserved as below, then names in order.
            let keys: Vec<Key> = names.iter().map(|name| Self::key(name)).collect();
            let mut counts = [0; SHARDS];
            keys.iter().for_each(|&key| counts[shard(key)] += 1);
            for (table, count) in self.shards.iter_mut().zip(counts) {
                table.reserve(count);
            }
            return names.into_iter().zip(keys).map(|(name, key)| self.intern_keyed(name, key)).collect();
        }
        self.intern_all_parallel(par, names)
    }

    /// [`Self::intern_all`] of a large batch, across threads.
    fn intern_all_parallel(&mut self, par: &bald_par::Par, names: Vec<Cow<'a, [u8]>>) -> Vec<usize> {
        // Route the names to shards, keeping batch order in each shard, and
        // take their hashes by ID while their bytes are read.
        let chunk = names.len().div_ceil(rayon::current_num_threads() * 4);
        let (routed, hashes): (Vec<Vec<Vec<Slot>>>, Vec<Vec<u64>>) = par
            .chunks(&names, chunk)
            .enumerate()
            .map(|(index, names)| {
                let room = names.len().div_ceil(SHARDS) * 5 / 4;
                let mut routes: Vec<Vec<Slot>> = (0..SHARDS).map(|_| Vec::with_capacity(room)).collect();
                let mut hashes = Vec::with_capacity(names.len());
                for (offset, name) in names.iter().enumerate() {
                    let key = Self::key(name);
                    routes[shard(key)].push(Slot::new(key, PENDING_ID | (index * chunk + offset) as u32));
                    hashes.push(bald_name_table::hash_slice(name));
                }
                (routes, hashes)
            })
            .unzip();
        // Shards resolve names in batch order; a new one is tagged with its first batch position.
        let first: Vec<AtomicBool> = par.into_iter(0..names.len()).map(|_| AtomicBool::new(false)).collect();
        let resolved: Vec<Vec<(u32, u32)>> = par
            .iter_mut(&mut self.shards)
            .enumerate()
            .map(|(index, table)| {
                let routed = || routed.iter().map(|routes| &routes[index]);
                let mut out = Vec::with_capacity(routed().map(Vec::len).sum());
                table.reserve(out.capacity());
                for routed in routed() {
                    table.enter_all(routed, |name, id, new| {
                        let position = name.id & !PENDING_ID;
                        if new {
                            first[position as usize].store(true, Ordering::Relaxed);
                        }
                        out.push((position, id));
                    });
                }
                out
            })
            .collect();
        // New IDs follow first occurrences in batch order.
        let first: Vec<bool> = par.into_iter(first).map(AtomicBool::into_inner).collect();
        let mut ends = 0;
        let starts: Vec<usize> = (par.chunks(&first, chunk))
            .map(|chunk| chunk.iter().filter(|&&new| new).count())
            .collect::<Vec<_>>()
            .into_iter()
            .map(|count| {
                ends += count;
                self.count + ends - count
            })
            .collect();
        let new_ids: Vec<usize> = par
            .chunks(&first, chunk)
            .zip(&starts)
            .flat_map_iter(|(chunk, &next)| {
                let mut next = next;
                chunk.iter().map(move |&new| {
                    next += usize::from(new);
                    next.wrapping_sub(1)
                })
            })
            .collect();
        let ids: Vec<AtomicUsize> = par.into_iter(0..names.len()).map(|_| AtomicUsize::new(0)).collect();
        par.iter_mut(&mut self.shards).zip(resolved).for_each(|(table, resolved)| {
            for (position, id) in resolved {
                let id = if id & PENDING_ID != 0 { new_ids[(id & !PENDING_ID) as usize] } else { id as usize };
                ids[position as usize].store(id, Ordering::Relaxed);
            }
            // This batch's names take their final IDs in one pass in memory order, not a probe for each.
            for entry in table.iter_mut().filter(|id| **id & PENDING_ID != 0) {
                *entry = new_ids[(*entry & !PENDING_ID) as usize] as u32;
            }
        });
        // New `__imp_` names, in ID order: first occurrences in batch order.
        let import_names: Vec<Vec<_>> = (par.chunks(&first, chunk).zip(par.chunks(&names, chunk)).enumerate())
            .map(|(index, (first, names))| {
                (first.iter().zip(names).enumerate())
                    .filter(|&(_, (&new, name))| new && name.starts_with(b"__imp_"))
                    .map(|(offset, (_, name))| (new_ids[index * chunk + offset], name.clone()))
                    .collect()
            })
            .collect();
        self.import_names.extend(import_names.into_iter().flatten());
        // Appended in runs, each to where its first new ID puts it.
        let before = |run: usize| starts.get(run).map_or(ends, |start| start - self.count);
        let run = |run: usize| before(run + 1) - before(run);
        let new = |at: usize| (first[at * chunk..]).iter().take(chunk).enumerate().filter(|(_, new)| **new);
        let runs = || par.into_iter(0..starts.len());
        let new_hashes = runs().map(|at| {
            Exactly(new(at).map(move |(i, _)| at * chunk + i).map(|i| hashes[i / chunk][i % chunk]), run(at))
        });
        let new_names =
            runs().map(|at| Exactly(new(at).map(move |(i, _)| at * chunk + i).map(|i| names[i].clone()), run(at)));
        bald_parallel_write::reserve_to(par, &mut self.hashes, self.count + ends);
        bald_parallel_write::reserve_to(par, &mut self.names, self.count + ends);
        par.extend(&mut self.hashes, runs::ordered(new_hashes, &before));
        par.extend(&mut self.names, runs::ordered(new_names, &before));
        self.count += ends;
        // Many millions of names, each of which may own its bytes.
        par.into_iter(names).for_each(drop);
        par.into_iter(ids).map(AtomicUsize::into_inner).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn archive_names_preserve_borrows_and_owned_names_across_growth() {
        let mut names = ArchiveNames::default();
        let borrowed = b"borrowed";
        let id = names.intern_cow(std::borrow::Cow::Borrowed(borrowed));
        assert_eq!(names.intern(borrowed), id);
        assert_eq!(names.intern_owned(borrowed.to_vec()), id);
        for i in 0..1024 {
            let name = format!("symbol_{i}").into_bytes();
            let id = names.intern_owned(name.clone());
            assert_eq!(names.lookup(&name), Some(id));
            assert_eq!(names.intern(&name), id);
        }
        assert!(matches!(names.names[id], std::borrow::Cow::Borrowed(_)));
        assert_eq!(names.names[id].as_ptr(), borrowed.as_ptr());
        assert_eq!(names.symbol_count(), 1025);
    }
}
