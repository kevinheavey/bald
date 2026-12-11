//! Archive symbol-name IDs, dense in first-interning order. The table is
//! sharded by hash so large batches (archive indexes, every eager object's
//! symbols) intern in parallel while assigning exactly the IDs that serial
//! interning in batch order would.

use rayon::prelude::*;
use std::borrow::Cow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;
/// Smaller batches are not worth routing through the shards in parallel.
const PARALLEL_MIN: usize = 16 * 1024;
/// Shards hold IDs only, in cache; names and hashes are kept by ID.
type Shard = hashbrown::HashTable<u32>;
/// A running batch's entry, by the batch position of its first occurrence.
const PENDING_ID: u32 = 1 << 31;

pub struct ArchiveNames<'a> {
    shards: Vec<Shard>,
    /// Each ID's name, by ID.
    pub(crate) names: Vec<Cow<'a, [u8]>>,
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
        let shards = (0..SHARDS).map(|_| Shard::new()).collect();
        Self { shards, names: Vec::new(), count: 0, import_names: Vec::new(), table, hashes: Vec::new() }
    }
}

/// hashbrown probes with a hash's low bits and tags with its top seven: pick
/// the shard from a remix of every bit, leaving both their entropy.
fn shard(hash: u64) -> usize {
    (hash.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (u64::BITS - SHARD_BITS)) as usize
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
    /// This table's identity among the link's tables: objects record their
    /// symbols' IDs under it (`CoffObject::name_ids`).
    pub fn table(&self) -> u64 {
        self.table
    }
    pub(crate) fn hash(name: &[u8]) -> u64 {
        bald_name_table::hash_slice(name)
    }
    /// Every interned name with its ID, in no particular order.
    pub fn iter(&self) -> impl Iterator<Item = (usize, &[u8])> {
        self.shards.iter().flat_map(|shard| shard.iter().map(|&id| (id as usize, &*self.names[id as usize])))
    }
    /// [`Self::iter`], one shard at a time across threads.
    pub fn par_iter(&self, par: &bald_par::Par) -> impl rayon::iter::ParallelIterator<Item = (usize, &[u8])> {
        use rayon::iter::ParallelIterator as _;
        let names = &self.names;
        par.iter(&self.shards).flat_map_iter(move |shard| shard.iter().map(|&id| (id as usize, &*names[id as usize])))
    }
    /// Import slot spellings, recorded as new names are inserted.
    pub fn import_names(&self) -> impl ExactSizeIterator<Item = (usize, &Cow<'a, [u8]>)> {
        self.import_names.iter().map(|(id, name)| (*id, name))
    }
    pub fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.lookup_hashed(name, Self::hash(name))
    }
    pub(crate) fn lookup_hashed(&self, name: &[u8], hash: u64) -> Option<usize> {
        let names = &self.names;
        self.shards[shard(hash)].find(hash, |&id| *names[id as usize] == *name).map(|&id| id as usize)
    }
    pub fn intern(&mut self, name: &[u8]) -> usize {
        match self.lookup(name) {
            Some(id) => id,
            None => self.intern_owned(name.to_vec()),
        }
    }
    #[cfg(test)]
    pub(crate) fn intern_borrowed(&mut self, name: &'a [u8]) -> usize {
        self.intern_cow(Cow::Borrowed(name))
    }
    pub fn intern_owned(&mut self, name: Vec<u8>) -> usize {
        self.intern_cow(Cow::Owned(name))
    }
    pub(crate) fn intern_cow(&mut self, name: Cow<'a, [u8]>) -> usize {
        let hash = Self::hash(&name);
        self.intern_hashed(name, hash)
    }
    pub(crate) fn intern_hashed(&mut self, name: Cow<'a, [u8]>, hash: u64) -> usize {
        if let Some(id) = self.lookup_hashed(&name, hash) {
            return id;
        }
        self.insert_missing_hashed(name, hash)
    }

    /// Insert a spelling whose hash lookup already proved it absent.
    #[inline]
    pub(crate) fn insert_missing_hashed(&mut self, name: Cow<'a, [u8]>, hash: u64) -> usize {
        let id = self.count;
        let stored = u32::try_from(id).ok().filter(|&id| id < PENDING_ID).expect("fewer than 2^31 symbol names");
        self.count += 1;
        self.hashes.push(hash);
        if name.starts_with(b"__imp_") {
            self.record_import_name(id, name.clone());
        }
        self.names.push(name);
        let hashes = &self.hashes;
        self.shards[shard(hash)].insert_unique(hash, stored, |&id| hashes[id as usize]);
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
            let hashes: Vec<u64> = names.iter().map(|name| Self::hash(name)).collect();
            let mut counts = [0; SHARDS];
            hashes.iter().for_each(|&hash| counts[shard(hash)] += 1);
            for (table, count) in self.shards.iter_mut().zip(counts) {
                table.reserve(count, |&id| self.hashes[id as usize]);
            }
            return names.into_iter().zip(hashes).map(|(name, hash)| self.intern_hashed(name, hash)).collect();
        }
        self.intern_all_parallel(par, names)
    }

    /// [`Self::intern_all`] of a large batch, across threads.
    fn intern_all_parallel(&mut self, par: &bald_par::Par, names: Vec<Cow<'a, [u8]>>) -> Vec<usize> {
        let hashes: Vec<u64> = par.iter(&names).map(|name| Self::hash(name)).collect();
        // Route batch positions to shards, keeping batch order in each shard.
        let chunk = names.len().div_ceil(rayon::current_num_threads() * 4);
        let routed: Vec<Vec<Vec<u32>>> = par
            .chunks(&hashes, chunk)
            .enumerate()
            .map(|(index, hashes)| {
                let mut routes = vec![Vec::new(); SHARDS];
                for (offset, &hash) in hashes.iter().enumerate() {
                    routes[shard(hash)].push((index * chunk + offset) as u32);
                }
                routes
            })
            .collect();
        // Each shard resolves its names in batch order. A name new to the
        // table is inserted once, tagged with its first batch position.
        let first = (0..names.len()).map(|_| AtomicBool::new(false)).collect::<Vec<_>>();
        let (stored_names, stored_hashes) = (&self.names, &self.hashes);
        // A shard entry's name and hash, final or pending.
        let name_of = |id: u32| {
            if id & PENDING_ID != 0 { &*names[(id & !PENDING_ID) as usize] } else { &*stored_names[id as usize] }
        };
        let hash_of = |&id: &u32| {
            if id & PENDING_ID != 0 { hashes[(id & !PENDING_ID) as usize] } else { stored_hashes[id as usize] }
        };
        let resolved: Vec<Vec<(u32, u32)>> = par
            .iter_mut(&mut self.shards)
            .enumerate()
            .map(|(index, table)| {
                let routed = || routed.iter().flat_map(|routes| &routes[index]);
                let mut out = Vec::with_capacity(routed().count());
                // Grown once, not by doubling from each insert.
                table.reserve(out.capacity(), hash_of);
                for &position in routed() {
                    let at = position as usize;
                    let (hash, name) = (hashes[at], &names[at]);
                    // One probe finds the name or the slot it goes in.
                    let id = match table.entry(hash, |&id| name_of(id) == &**name, hash_of) {
                        hashbrown::hash_table::Entry::Occupied(entry) => *entry.get(),
                        hashbrown::hash_table::Entry::Vacant(slot) => {
                            first[at].store(true, Ordering::Relaxed);
                            *slot.insert(PENDING_ID | position).get()
                        }
                    };
                    out.push((position, id));
                }
                out
            })
            .collect();
        // New IDs follow first occurrences in batch order.
        let first: Vec<bool> = first.into_iter().map(AtomicBool::into_inner).collect();
        let starts: Vec<usize> = par
            .chunks(&first, chunk)
            .map(|chunk| chunk.iter().filter(|&&new| new).count())
            .collect::<Vec<_>>()
            .into_iter()
            .scan(self.count, |next, count| {
                let start = *next;
                *next += count;
                Some(start)
            })
            .collect();
        let new_ids: Vec<usize> = par
            .chunks(&first, chunk)
            .zip(starts)
            .flat_map_iter(|(chunk, mut next)| {
                chunk.iter().map(move |&new| {
                    next += usize::from(new);
                    next.wrapping_sub(1)
                })
            })
            .collect();
        let ids = (0..names.len()).map(|_| AtomicUsize::new(0)).collect::<Vec<_>>();
        par.iter_mut(&mut self.shards).zip(resolved).for_each(|(table, resolved)| {
            for (position, id) in resolved {
                let id = if id & PENDING_ID != 0 { new_ids[(id & !PENDING_ID) as usize] } else { id as usize };
                ids[position as usize].store(id, Ordering::Relaxed);
            }
            // The names this batch inserted take their final IDs: one pass
            // over the shard in memory order, not a probe for each.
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
        self.hashes.extend(first.iter().zip(&hashes).filter(|&(&new, _)| new).map(|(_, &hash)| hash));
        self.names.extend(first.iter().zip(names).filter(|&(&new, _)| new).map(|(_, name)| name));
        self.count += first.iter().filter(|&&new| new).count();
        ids.into_iter().map(AtomicUsize::into_inner).collect()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn hashes_follow_ids_through_serial_and_batch_interning() {
        let serial: Vec<Vec<u8>> = (0..100).map(|i| format!("serial-{i}").into_bytes()).collect();
        let batch: Vec<Vec<u8>> = (0..40_000).map(|i| format!("batch-{}", i % 30_000).into_bytes()).collect();
        let mut names = ArchiveNames::default();
        for name in &serial {
            names.intern(name);
        }
        bald_test_support_par::par(|par| {
            names.intern_all(par, batch.iter().map(|name| std::borrow::Cow::Borrowed(name.as_slice())).collect())
        });
        for (id, name) in names.iter() {
            assert_eq!(names.hash_of(id), Some(ArchiveNames::hash(name)), "{id}");
        }
        assert_eq!(names.hash_of(names.symbol_count()), None);
    }

    use super::*;

    #[test]
    fn serial_and_parallel_batches_cache_import_names_once_with_final_ids() {
        let mut names = ArchiveNames::default();
        let seeded = names.intern(b"__imp_seeded");
        assert_eq!(names.intern(b"__imp_seeded"), seeded);
        let batch = (0..20_000)
            .map(|i| {
                Cow::Owned(if i % 997 == 0 {
                    b"__imp_later".to_vec()
                } else if i % 991 == 0 {
                    b"__imp_seeded".to_vec()
                } else {
                    format!("ordinary{i}").into_bytes()
                })
            })
            .collect();
        bald_test_support_par::par(|par| names.intern_all(par, batch));
        let slots = names.import_names().map(|(id, name)| (id, name.to_vec())).collect::<Vec<_>>();
        assert_eq!(slots.len(), 2);
        for (id, name) in &slots {
            assert_eq!(names.lookup(name), Some(*id));
            assert_eq!(id & PENDING_ID as usize, 0, "a pending batch ID cannot escape");
        }
        let aliases = bald_test_support_par::par(|par| crate::auto_import::aliases(par, &mut names));
        for (slot, name) in slots {
            let public = names.lookup(&name[6..]).expect("bare names are interned before lazy references");
            assert!(aliases.contains(&(public, slot)));
        }
    }

    #[test]
    fn batches_assign_serial_ids() {
        let name = |i: usize| format!("sym{}", (i * 7919) % 40_000).into_bytes();
        let mut serial = ArchiveNames::default();
        let mut batched = ArchiveNames::default();
        for i in 0..1000 {
            assert_eq!(serial.intern_owned(name(i)), batched.intern_owned(name(i)));
        }
        let batch: Vec<Vec<u8>> = (500..60_000).map(name).collect();
        let expected: Vec<usize> = batch.iter().map(|n| serial.intern(n)).collect();
        let owned = batch.into_iter().map(Cow::Owned).collect();
        assert_eq!(bald_test_support_par::par(|par| batched.intern_all(par, owned)), expected);
        assert_eq!(batched.symbol_count(), serial.symbol_count());
        for i in 0..70_000 {
            assert_eq!(batched.intern_owned(name(i)), serial.intern_owned(name(i)));
        }
    }
}
