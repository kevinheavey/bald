//! A loaded relink cache's entries by input path, built on several threads.
//!
//! Every relink loads the index before anything else can be decided. As a
//! map holding each entry (176 bytes) it took one thread 10-13 ms of every
//! relink of Bald's own debug build, whose cache holds 75,000. Here each
//! thread decodes its share of the entries in place, and the places are
//! found by path through 64 tables, each filled on its own thread in the
//! entries' order.

use hashbrown::HashTable;
use std::hash::Hasher as _;

const SHARDS: usize = 64;
/// Fewer entries than this are indexed on the calling thread.
const PARALLEL_FROM: usize = 16_384;

/// Entries keyed by path, each path once: of entries with one path, the
/// last is kept, after `repeated` adjusted it.
pub struct Index<'k, V> {
    entries: Vec<Option<(&'k [u8], V)>>,
    /// Each live entry's path hash and place, in the shard its hash picks.
    shards: Vec<HashTable<(u64, u32)>>,
    live: usize,
}

type Slot<'a, 'k, V> = &'a Option<(&'k [u8], V)>;
/// An entry's place while it is decoded.
type Unset<'k, V> = std::mem::MaybeUninit<Option<(&'k [u8], V)>>;
/// A shard's places, and the earlier and later places of each path seen twice.
type Shard = Option<(HashTable<(u64, u32)>, Vec<(usize, usize)>)>;
pub type Iter<'a, 'k, V> = std::iter::FilterMap<
    std::slice::Iter<'a, Option<(&'k [u8], V)>>,
    fn(Slot<'a, 'k, V>) -> Option<(&'a &'k [u8], &'a V)>,
>;

fn hash(path: &[u8]) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    hasher.write(path);
    hasher.finish()
}

fn shard_of(hash: u64) -> usize {
    // The table hashes by the low bits; the shard is told by the high ones.
    (hash >> 58) as usize % SHARDS
}

fn threads(count: usize) -> usize {
    if count < PARALLEL_FROM { 1 } else { std::thread::available_parallelism().map_or(1, usize::from).min(8) }
}

/// A bad key can be skipped, while malformed record geometry invalidates the index.
pub enum Decision<T> {
    Index(T),
    Skip,
    Invalid,
}

type Entry<'k, V> = Option<(&'k [u8], V)>;

#[inline(always)]
fn decode_rows<'k, V: Send>(
    count: usize,
    threads: usize,
    decode: impl Fn(usize) -> Decision<(&'k [u8], V)> + Sync,
) -> Option<(Vec<Entry<'k, V>>, Vec<u64>)> {
    let mut entries: Vec<Option<(&'k [u8], V)>> = Vec::with_capacity(count);
    let mut hashes = vec![0u64; count];
    let per = count.div_ceil(threads).max(1);
    let failed = std::sync::atomic::AtomicBool::new(false);
    {
        let slots = &mut entries.spare_capacity_mut()[..count];
        #[cfg(all(test, kani))]
        let trace = proofs::Trace::new(slots);
        #[cfg(all(test, kani))]
        let written = &trace;
        let decode = &decode;
        let failed = &failed;
        let fill = move |first: usize, slots: &mut [Unset<'k, V>], hashes: &mut [u64]| {
            for (at, (slot, hash_slot)) in slots.iter_mut().zip(hashes.iter_mut()).enumerate() {
                let entry = match decode(first + at) {
                    Decision::Index(entry) => Some(entry),
                    Decision::Skip => None,
                    Decision::Invalid => {
                        failed.store(true, std::sync::atomic::Ordering::Relaxed);
                        None
                    }
                };
                *hash_slot = entry.as_ref().map_or(0, |(path, _)| hash(path));
                #[cfg(all(test, kani))]
                written.record(slot);
                slot.write(entry);
            }
        };
        let mut pieces = slots.chunks_mut(per).zip(hashes.chunks_mut(per)).enumerate();
        let first = pieces.next();
        #[cfg(not(all(test, kani)))]
        std::thread::scope(|scope| {
            for (piece, (slots, hashes)) in pieces {
                scope.spawn(move || fill(piece * per, slots, hashes));
            }
            if let Some((_, (slots, hashes))) = first {
                fill(0, slots, hashes);
            }
        });
        #[cfg(all(test, kani))]
        {
            // Visit the worker's chunk before the caller's. They have
            // disjoint mutable slices and failure can only be set to true.
            let (piece, (slots, hashes)) = pieces.next().unwrap();
            assert!(pieces.next().is_none());
            fill(piece * per, slots, hashes);
            let (_, (slots, hashes)) = first.unwrap();
            fill(0, slots, hashes);
            written.check();
        }
    }
    // SAFETY: every slot of the first `count` was written above, once.
    unsafe { entries.set_len(count) };
    if failed.into_inner() {
        return None;
    }
    Some((entries, hashes))
}

// Counting sort keeps duplicate paths in input order even across worker
// boundaries. Each cursor starts at the first row of its shard and ends
// just past the last. Skipped rows have hash zero and no table entry.
fn shard_order(hashes: &[u64]) -> (Vec<usize>, [usize; SHARDS]) {
    let mut sizes = [0; SHARDS];
    for &hash in hashes {
        sizes[shard_of(hash)] += 1;
    }
    let mut total = 0;
    let mut ends = sizes.map(|len| {
        let start = total;
        total += len;
        start
    });
    let mut order = vec![0; hashes.len()];
    for (at, &hash) in hashes.iter().enumerate() {
        let end = &mut ends[shard_of(hash)];
        order[*end] = at;
        *end += 1;
    }
    (order, ends)
}

// Share insertion between the direct and partitioned walks. The proof supplies a
// linear table with the same lookup interface, including the equality predicate.
macro_rules! index_row {
    ($entries:ident, $hashes:ident, $at:ident, $table:ident, $replaced:ident) => {{
        let hash = $hashes[$at];
        let Some((path, _)) = $entries[$at].as_ref() else { continue };
        let same = |&(_, place): &(u64, u32)| $entries[place as usize].as_ref().is_some_and(|(p, _)| p == path);
        let place = u32::try_from($at).ok()?;
        match $table.find_mut(hash, same) {
            Some(slot) => {
                $replaced.push((slot.1 as usize, $at));
                slot.1 = place;
            }
            None => _ = $table.insert_unique(hash, (hash, place), |&(hash, _)| hash),
        }
    }};
}

#[inline(always)]
fn replace<V>(entries: &mut [Entry<'_, V>], (earlier, later): (usize, usize), repeated: &impl Fn(&mut V)) {
    entries[earlier] = None;
    if let Some((_, value)) = entries[later].as_mut() {
        repeated(value);
    }
}

impl<'k, V: Send + Sync> Index<'k, V> {
    /// Index what `decode` gives for each of `0..count`. `decode` saying
    /// Invalid fails the whole, while Skip leaves the row out.
    pub fn decoded(
        count: usize,
        decode: impl Fn(usize) -> Decision<(&'k [u8], V)> + Sync,
        repeated: impl Fn(&mut V) + Sync,
    ) -> Option<Self> {
        let threads = threads(count);
        let (mut entries, hashes) = decode_rows(count, threads, decode)?;
        let parts: Vec<Shard> = if count < SHARDS * 8 {
            // With few rows per shard, populate the tables directly.
            // Keep duplicate callbacks in shard order as on the parallel path.
            let mut buckets: Vec<_> = (0..SHARDS).map(|_| (HashTable::new(), Vec::new())).collect();
            for (at, &hash) in hashes.iter().enumerate() {
                let (table, replaced) = &mut buckets[shard_of(hash)];
                index_row!(entries, hashes, at, table, replaced);
            }
            buckets.into_iter().map(Some).collect()
        } else {
            let (order, ends) = shard_order(&hashes);
            let fill = |shard: usize| {
                let start = if shard == 0 { 0 } else { ends[shard - 1] };
                let rows = &order[start..ends[shard]];
                // Skipped rows also land in shard zero. Avoid reserving a table for them.
                let mut table = if shard == 0 { HashTable::new() } else { HashTable::with_capacity(rows.len()) };
                let mut replaced = Vec::new();
                for &at in rows {
                    index_row!(entries, hashes, at, table, replaced);
                }
                Some((table, replaced))
            };
            if threads == 1 {
                (0..SHARDS).map(fill).collect()
            } else {
                let fill = &fill;
                std::thread::scope(|scope| {
                    let mut work: Vec<_> = (0..SHARDS)
                        .collect::<Vec<_>>()
                        .chunks(SHARDS.div_ceil(threads))
                        .map(<[usize]>::to_vec)
                        .collect();
                    let first = work.remove(0);
                    let others: Vec<_> = work
                        .into_iter()
                        .map(|shards| scope.spawn(move || shards.into_iter().map(fill).collect::<Vec<_>>()))
                        .collect();
                    let mut parts: Vec<_> = first.into_iter().map(fill).collect();
                    for other in others {
                        parts.extend(other.join().unwrap_or_default());
                    }
                    parts
                })
            }
        };
        let mut shards = Vec::with_capacity(SHARDS);
        let mut replaced = Vec::new();
        for part in parts {
            let (table, gone) = part?;
            shards.push(table);
            replaced.extend(gone);
        }
        if shards.len() != SHARDS {
            return None;
        }
        for pair in replaced {
            replace(&mut entries, pair, &repeated);
        }
        let live = shards.iter().map(HashTable::len).sum();
        Some(Index { entries, shards, live })
    }
}

impl<'k, V> Index<'k, V> {
    pub fn get<Q: AsRef<[u8]> + ?Sized>(&self, key: &Q) -> Option<&V> {
        let key = key.as_ref();
        let hash = hash(key);
        let same = |&(_, place): &(u64, u32)| self.entries[place as usize].as_ref().is_some_and(|(p, _)| *p == key);
        let &(_, place) = self.shards[shard_of(hash)].find(hash, same)?;
        self.entries[place as usize].as_ref().map(|(_, value)| value)
    }

    pub fn contains_key<Q: AsRef<[u8]> + ?Sized>(&self, key: &Q) -> bool {
        self.get(key).is_some()
    }

    pub fn iter(&self) -> Iter<'_, 'k, V> {
        self.entries.iter().filter_map(|slot| slot.as_ref().map(|(path, value)| (path, value)))
    }

    pub fn keys(&self) -> impl Iterator<Item = &&'k [u8]> + Clone {
        self.iter().map(|(path, _)| path)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> + Clone {
        self.iter().map(|(_, value)| value)
    }

    pub fn len(&self) -> usize {
        self.live
    }

    pub fn is_empty(&self) -> bool {
        self.live == 0
    }
}

impl<V, Q: AsRef<[u8]> + ?Sized> std::ops::Index<&Q> for Index<'_, V> {
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no cache entry for that path")
    }
}

impl<'a, 'k, V> IntoIterator for &'a Index<'k, V> {
    type Item = (&'a &'k [u8], &'a V);
    type IntoIter = Iter<'a, 'k, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::{Decision, Index};

    fn check(count: usize) {
        // Every fifth entry repeats the path of the one five before it; every seventh is skipped.
        let paths: Vec<String> =
            (0..count).map(|at| format!("lib.a(m{}.o)", if at % 5 == 4 { at - 4 } else { at })).collect();
        let index = Index::decoded(
            count,
            |at| if at % 7 != 6 { Decision::Index((paths[at].as_bytes(), at)) } else { Decision::Skip },
            |value| *value += 1_000_000,
        )
        .unwrap();
        let mut known = std::collections::HashMap::new();
        for at in (0..count).filter(|at| at % 7 != 6) {
            known.entry(paths[at].clone()).and_modify(|value| *value = at + 1_000_000).or_insert(at);
        }
        let mut expected: Vec<(String, usize)> = known.into_iter().collect();
        assert_eq!(index.len(), expected.len());
        for (path, value) in &expected {
            assert_eq!(index.get(path), Some(value), "{path}");
        }
        assert!(!index.contains_key("absent.o"));
        let mut listed: Vec<(String, usize)> =
            index.iter().map(|(path, value)| (String::from_utf8(path.to_vec()).unwrap(), *value)).collect();
        listed.sort();
        expected.sort();
        assert_eq!(listed, expected);
    }

    #[test]
    fn repeated_and_skipped_entries_index_alike_on_one_thread_or_several() {
        check(0);
        check(1);
        check(16);
        check(1_000);
        check(40_000);
    }

    #[test]
    fn repeated_path_across_chunks_retains_only_the_last_value() {
        for count in [16, 512, 40_000] {
            let index = Index::decoded(
                count,
                |at| {
                    if [0, count / 2, count - 1].contains(&at) {
                        Decision::Index((&b"duplicate.o"[..], (at, false)))
                    } else {
                        Decision::Skip
                    }
                },
                |value| value.1 = true,
            )
            .unwrap();
            assert_eq!(index.len(), 1);
            assert_eq!(index.get("duplicate.o"), Some(&(count - 1, true)));
        }
    }

    #[test]
    fn an_entry_that_fails_to_decode_fails_the_whole() {
        assert!(
            Index::<u32>::decoded(
                3,
                |at| if at == 1 { Decision::Invalid } else { Decision::Index((&b"x"[..], 0)) },
                |_| ()
            )
            .is_none()
        );
        assert!(
            Index::<u32>::decoded(40_000, |at| if at == 30_000 { Decision::Invalid } else { Decision::Skip }, |_| ())
                .is_none()
        );
    }
}

#[cfg(all(test, kani))]
mod proofs;
