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

/// Names, each with its [`Hashed`].
pub type HashedNames<'a> = (Vec<Cow<'a, [u8]>>, Vec<Hashed>);

/// Some names of a batch, with their [`Hashed`] if those are known.
type Part<'n, 'a> = (&'n [Cow<'a, [u8]>], Option<&'n [Hashed]>);

/// What a name's bytes are read for to intern it: its key and its hash.
#[derive(Clone, Copy, Debug)]
pub struct Hashed([u64; 3]);

impl Hashed {
    pub fn new(name: &[u8]) -> Self {
        let key: u128 = index::key(name);
        Self([key as u64, (key >> 64) as u64, bald_name_table::hash_slice(name)])
    }
    pub fn key(self) -> Key {
        self.parts().0
    }
    fn parts(self) -> (Key, u64) {
        let [low, high, hash] = self.0;
        (u128::from(high) << 64 | u128::from(low), hash)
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

    /// Room in each shard for `keys`, as a batch over several threads makes:
    /// the order that `iter` gives depends on it.
    fn reserve(&mut self, keys: impl Iterator<Item = Key>) {
        let mut counts = [0; SHARDS];
        keys.for_each(|key| counts[shard(key)] += 1);
        for (table, count) in self.shards.iter_mut().zip(counts) {
            table.reserve(count);
        }
    }

    /// [`Self::intern_all`] of the lists' names, one list after another, whose
    /// [`Hashed`] are known. The lists are not joined: a large link's take
    /// hundreds of megabytes.
    pub fn intern_lists(&mut self, par: &bald_par::Par, lists: Vec<HashedNames<'a>>) -> Vec<usize> {
        assert!(lists.iter().all(|(names, hashed)| hashed.len() == names.len()), "each name has its hash");
        let count: usize = lists.iter().map(|(names, _)| names.len()).sum();
        let fits = (self.count.checked_add(count)).is_some_and(|end| end < PENDING_ID as usize);
        if count < PARALLEL_MIN || !fits || rayon::current_num_threads() == 1 {
            if count >= PARALLEL_MIN && fits {
                self.reserve(lists.iter().flat_map(|(_, hashed)| hashed).map(|hashed| hashed.key()));
            }
            let names = lists.into_iter().flat_map(|(names, hashed)| names.into_iter().zip(hashed));
            return names.map(|(name, hashed)| self.intern_keyed(name, hashed.parts().0)).collect();
        }
        // Chunks of whole lists and of about as many names, but for long lists.
        let chunk = count.div_ceil(rayon::current_num_threads() * 4);
        let mut chunks: Vec<Vec<Part<'_, 'a>>> = vec![Vec::new()];
        let mut room = chunk;
        for (mut names, mut hashed) in lists.iter().map(|(names, hashed)| (&names[..], &hashed[..])) {
            while !names.is_empty() {
                let take = if names.len() <= chunk { names.len() } else { room.min(names.len()) };
                let (first, rest) = names.split_at(take);
                let (first_hashed, rest_hashed) = hashed.split_at(take);
                chunks.last_mut().expect("there is one").push((first, Some(first_hashed)));
                (names, hashed) = (rest, rest_hashed);
                room = room.saturating_sub(take);
                if room == 0 {
                    chunks.push(Vec::new());
                    room = chunk;
                }
            }
        }
        let ids = self.intern_chunks(par, &chunks);
        drop(chunks);
        par.into_iter(lists).for_each(drop);
        ids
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
            self.reserve(keys.iter().copied());
            return names.into_iter().zip(keys).map(|(name, key)| self.intern_keyed(name, key)).collect();
        }
        let chunk = names.len().div_ceil(rayon::current_num_threads() * 4);
        let chunks: Vec<_> = names.chunks(chunk).map(|names| vec![(names, None)]).collect();
        let ids = self.intern_chunks(par, &chunks);
        drop(chunks);
        // Many millions of names, each of which may own its bytes.
        par.into_iter(names).for_each(drop);
        ids
    }

    /// [`Self::intern_all`] of a large batch, across threads: the names of
    /// each chunk's lists, with their [`Hashed`] where those are known.
    fn intern_chunks(&mut self, par: &bald_par::Par, chunks: &[Vec<Part<'_, 'a>>]) -> Vec<usize> {
        // Where each chunk's names start in the batch, and the last's end.
        let mut count = 0;
        let mut bounds = vec![0];
        for chunk in chunks {
            count += chunk.iter().map(|(names, _)| names.len()).sum::<usize>();
            bounds.push(count);
        }
        let range = |chunk: usize| bounds[chunk]..bounds[chunk + 1];
        // Route the names to shards, keeping batch order in each shard.
        let routed: Vec<Vec<Vec<Slot>>> = (par.iter(chunks).enumerate())
            .map(|(index, lists)| {
                let room = range(index).len().div_ceil(SHARDS) * 5 / 4;
                let mut routes: Vec<Vec<Slot>> = (0..SHARDS).map(|_| Vec::with_capacity(room)).collect();
                let mut at = bounds[index];
                for (names, hashed) in lists {
                    for (offset, name) in names.iter().enumerate() {
                        let key = hashed.map_or_else(|| Self::key(name), |hashed| hashed[offset].parts().0);
                        routes[shard(key)].push(Slot::new(key, PENDING_ID | at as u32));
                        at += 1;
                    }
                }
                routes
            })
            .collect();
        // Shards resolve names in batch order; a new one is tagged with its first batch position.
        let first: Vec<AtomicBool> = par.into_iter(0..count).map(|_| AtomicBool::new(false)).collect();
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
        let starts: Vec<usize> = (par.into_iter(0..chunks.len()))
            .map(|chunk| first[range(chunk)].iter().filter(|&&new| new).count())
            .collect::<Vec<_>>()
            .into_iter()
            .map(|count| {
                ends += count;
                self.count + ends - count
            })
            .collect();
        let new_ids = (par.into_iter(0..chunks.len())).map(|chunk| {
            let mut next = starts[chunk] as u32;
            first[range(chunk)].iter().map(move |&new| {
                next += u32::from(new);
                next.wrapping_sub(1)
            })
        });
        let new_ids: Vec<u32> = runs::collect(new_ids, |chunk| bounds[chunk]);
        let ids: Vec<AtomicUsize> = par.into_iter(0..count).map(|_| AtomicUsize::new(0)).collect();
        par.iter_mut(&mut self.shards).zip(resolved).for_each(|(table, resolved)| {
            for (position, id) in resolved {
                let id = if id & PENDING_ID != 0 { new_ids[(id & !PENDING_ID) as usize] } else { id };
                ids[position as usize].store(id as usize, Ordering::Relaxed);
            }
            // This batch's names take their final IDs in one pass in memory order, not a probe for each.
            for entry in table.iter_mut().filter(|id| **id & PENDING_ID != 0) {
                *entry = new_ids[(*entry & !PENDING_ID) as usize];
            }
        });
        // Each chunk's new names, with their places in the batch.
        let new = |chunk: usize| {
            let lists = chunks[chunk].iter().flat_map(|(names, hashed)| {
                names.iter().enumerate().map(move |(at, name)| (name, hashed.map(|hashed| hashed[at])))
            });
            (range(chunk).zip(&first[range(chunk)])).zip(lists).filter(|((_, new), _)| **new)
        };
        // New `__imp_` names, in ID order: first occurrences in batch order.
        let import_names: Vec<Vec<_>> = (par.into_iter(0..chunks.len()))
            .map(|chunk| {
                let imports = new(chunk).filter(|(_, (name, _))| name.starts_with(b"__imp_"));
                imports.map(|((at, _), (name, _))| (new_ids[at] as usize, name.clone())).collect()
            })
            .collect();
        self.import_names.extend(import_names.into_iter().flatten());
        // Appended in runs, each to where its first new ID puts it.
        let before = |run: usize| starts.get(run).map_or(ends, |start| start - self.count);
        let run = |run: usize| before(run + 1) - before(run);
        let runs = || par.into_iter(0..starts.len());
        let hash = |(_, (name, hashed)): (_, (&Cow<'a, [u8]>, Option<Hashed>))| {
            hashed.map_or_else(|| bald_name_table::hash_slice(name), |hashed| hashed.parts().1)
        };
        let new_hashes = runs().map(|at| Exactly(new(at).map(hash), run(at)));
        let new_names = runs().map(|at| Exactly(new(at).map(|(_, (name, _))| name.clone()), run(at)));
        bald_parallel_write::reserve_to(par, &mut self.hashes, self.count + ends);
        bald_parallel_write::reserve_to(par, &mut self.names, self.count + ends);
        par.extend(&mut self.hashes, runs::ordered(new_hashes, &before));
        par.extend(&mut self.names, runs::ordered(new_names, &before));
        self.count += ends;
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
