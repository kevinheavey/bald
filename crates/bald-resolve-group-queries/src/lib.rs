//! Names that can grow the undefined list while an archive group is visited.
use bald_input_name::{NameHashKeys, name_bytes_hash, name_confirm};
use bald_input_types::{GsymMeta, LazySym};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::LazyTable;
use hashbrown::HashTable;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

#[cfg(test)]
mod tests;

/// Distinct names, each with a number below [`QueryNames::len`]. Sharded by
/// hash, so that a large batch is entered in parallel, and the only table of
/// these names: finding the repeats, the closure's own lookups and the
/// tracker's all use it.
pub struct QueryNames<'link> {
    shards: Vec<HashTable<Numbered<'link>>>,
    /// Numbers before each shard's, once [`QueryNames::number`] ran.
    bases: Vec<usize>,
}
/// A name, its hash and its place in its shard.
type Numbered<'link> = (&'link [u8], u64, u32);

impl Default for QueryNames<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'link> QueryNames<'link> {
    pub fn new() -> Self {
        Self { shards: (0..SHARDS).map(|_| HashTable::new()).collect(), bases: Vec::new() }
    }

    fn enter(shard: &mut HashTable<Numbered<'link>>, name: &'link [u8], hash: u64) -> bool {
        let at = shard.len() as u32;
        match shard.entry(hash, |prior| prior.0 == name, |prior| prior.1) {
            hashbrown::hash_table::Entry::Occupied(_) => false,
            hashbrown::hash_table::Entry::Vacant(entry) => {
                entry.insert((name, hash, at));
                true
            }
        }
    }

    /// Whether the name is new.
    pub fn insert(&mut self, name: &'link [u8], hash: u64) -> bool {
        Self::enter(&mut self.shards[shard(hash)], name, hash)
    }

    /// Settle every name's number. No name may be added after.
    pub fn number(mut self) -> Self {
        let mut next = 0;
        self.bases = (self.shards.iter())
            .map(|shard| {
                let base = next;
                next += shard.len();
                base
            })
            .collect();
        self
    }

    pub fn len(&self) -> usize {
        self.shards.iter().map(HashTable::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn find(&self, hash: u64, name: &[u8]) -> Option<usize> {
        let shard = shard(hash);
        let &(_, _, at) = self.shards[shard].find(hash, |prior| prior.0 == name)?;
        Some(self.bases[shard] + at as usize)
    }

    pub fn names(&self) -> impl Iterator<Item = &'link [u8]> + '_ {
        self.shards.iter().flatten().map(|name| name.0)
    }

    /// Enter a batch, and return its new names, in the order that entering
    /// them one by one would.
    fn enter_all(&mut self, par: &bald_par::Par, named: &[Vec<Named<'link>>]) -> impl Iterator<Item = Named<'link>> {
        // A shard owns one flag for every name offered to it. Mark the
        // first occurrences there and visit the flags in input order.
        let mut keep: Vec<Vec<_>> = named.iter().map(|file| vec![false; file.len()]).collect();
        let chunk = named.len().div_ceil(rayon::current_num_threads() * 4).max(1);
        let chunks: Vec<_> = par
            .chunks(named, chunk)
            .zip(par.chunks_mut(&mut keep, chunk))
            .map(|(files, marks)| {
                let mut buckets: [_; SHARDS] = std::array::from_fn(|_| Vec::new());
                for (file, mask) in files.iter().zip(marks) {
                    for (&(name, confirm, _), slot) in file.iter().zip(mask) {
                        buckets[shard(confirm)].push((name, confirm, slot));
                    }
                }
                buckets
            })
            .collect();
        // Keep chunk order within a shard so the earliest row wins.
        let mut columns: [_; SHARDS] = std::array::from_fn(|_| Vec::with_capacity(chunks.len()));
        for row in chunks {
            for (column, bucket) in columns.iter_mut().zip(row) {
                column.push(bucket);
            }
        }
        par.iter_mut(&mut self.shards).zip(par.into_iter(columns)).for_each(|(table, column)| {
            for (name, confirm, slot) in column.into_iter().flatten() {
                if Self::enter(table, name, confirm) {
                    *slot = true;
                }
            }
        });
        named
            .iter()
            .zip(keep)
            .flat_map(|(names, mask)| names.iter().zip(mask).filter_map(|(&name, fresh)| fresh.then_some(name)))
    }
}

const SHARDS: usize = 64;
fn shard(hash: u64) -> usize {
    // Leave the low bits for the bucket and the high bits for hashbrown's
    // control byte. Using the top six left just one tag bit on 64-bit hosts.
    (hash >> 32) as usize % SHARDS
}
/// A name, its confirming hash and its lookup hash.
type Named<'link> = (&'link [u8], u64, u64);

pub fn collect<'link, T, R>(
    par: &bald_par::Par,
    files: &[T],
    lazy: &LazyTable,
    keys: &NameHashKeys,
    rename: &R,
) -> QueryNames<'link>
where
    T: ExtractionInput<'link> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    collect_with::<T, R, true>(par, files, lazy, keys, rename)
}
fn collect_with<'link, T, R, const BATCH: bool>(
    par: &bald_par::Par,
    files: &[T],
    lazy: &LazyTable,
    keys: &NameHashKeys,
    rename: &R,
) -> QueryNames<'link>
where
    T: ExtractionInput<'link> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
{
    let order = lazy.order();
    let mut first = FxHashMap::default();
    let mut repeated = FxHashSet::default();
    for index in 0..files.len() {
        let rank = order.read(index).group_pass().0;
        let archive = order.archive_start(index);
        if first.insert(rank, archive).is_some_and(|prior| prior != archive) {
            repeated.insert(rank);
        }
    }
    let mut queued = vec![false; files.len()];
    let mut pending = Vec::new();
    for (index, queued) in queued.iter_mut().enumerate() {
        if repeated.contains(&order.read(index).group_pass().0) {
            *queued = true;
            pending.push(index);
        }
    }
    let mut queries = QueryNames::new();
    let mut wrapped = Vec::new();
    if BATCH {
        while !pending.is_empty() {
            let mut lookups = Vec::new();
            // Name hashing reads each file alone; the table takes the names
            // in the serial order, so first occurrences are unchanged.
            let batch = std::mem::take(&mut pending);
            let mut add = |hash, confirm, len| lookups.push((hash, confirm, len));
            if batch.len() >= 64 && rayon::current_num_threads() > 1 {
                let named = |&index: &usize| {
                    let mut names = Vec::new();
                    references(files[index].extraction_view(), keys, |name, meta| names.push(hashed(keys, name, meta)));
                    names
                };
                let named: Vec<_> = par.iter(&batch).with_min_len(16).map(named).collect();
                for name in queries.enter_all(par, &named) {
                    follow(keys, rename, &mut wrapped, name, &mut add);
                }
            } else {
                for &index in &batch {
                    discover(files[index].extraction_view(), keys, rename, &mut queries, &mut wrapped, &mut add);
                }
            }
            let resolve = |mut reached: Vec<usize>, &(hash, confirm, len): &(u64, u64, usize)| {
                if let Some(entry) = lazy.entry(hash, confirm, len) {
                    lazy.for_each_provider(entry, |provider| reached.push(order.archive_start(provider)));
                }
                reached
            };
            let reached = if lookups.len() >= 4096 && rayon::current_num_threads() > 1 {
                par.iter(&lookups).with_min_len(1024).fold(Vec::new, resolve).reduce(Vec::new, |mut a, mut b| {
                    a.append(&mut b);
                    a
                })
            } else {
                lookups.iter().fold(Vec::new(), resolve)
            };
            for start in reached {
                queue_archive(lazy, &mut queued, &mut pending, start);
            }
        }
        return finish(queries, wrapped);
    }
    while let Some(index) = pending.pop() {
        discover(files[index].extraction_view(), keys, rename, &mut queries, &mut wrapped, |hash, confirm, len| {
            if let Some(entry) = lazy.entry(hash, confirm, len) {
                lazy.for_each_provider(entry, |provider| {
                    queue_archive(lazy, &mut queued, &mut pending, order.archive_start(provider));
                });
            }
        });
    }
    finish(queries, wrapped)
}

fn finish<'link>(mut queries: QueryNames<'link>, wrapped: Vec<(&'link [u8], u64)>) -> QueryNames<'link> {
    // Keep traversal's visited names separate from renamed tracking names:
    // a renamed spelling may itself be wrapped by another input reference.
    for (name, confirm) in wrapped {
        queries.insert(name, confirm);
    }
    queries
}

fn references<'link>(
    view: ExtractionView<'_, 'link>,
    keys: &NameHashKeys,
    mut add: impl FnMut(&'link [u8], Option<&GsymMeta>),
) {
    match view {
        ExtractionView::Object(object) => {
            let metadata = object.gsym_meta_all();
            for (index, symbol) in object.symbols[object.first_global..].iter().enumerate() {
                if symbol.is_common() || (symbol.is_undef() && symbol.binding() != bald_elf_types::STB_WEAK) {
                    let (name, _, _) = object.sym_name_hashed2_at(keys, object.first_global + index);
                    add(name, metadata.get(index));
                }
            }
        }
        ExtractionView::Summary { syms, meta, .. } => {
            for (index, symbol) in syms.iter().enumerate() {
                if let LazySym::StrongUndef(name) | LazySym::Common(name) = symbol {
                    add(name, meta.get(index));
                }
            }
        }
        ExtractionView::Dso(dso) => {
            for reference in &dso.refs {
                add(reference.name, None);
            }
        }
    }
}

fn queue_archive(lazy: &LazyTable, queued: &mut [bool], pending: &mut Vec<usize>, start: usize) {
    if queued[start] {
        return;
    }
    for (member, is_queued) in queued.iter_mut().enumerate().skip(start) {
        if lazy.order().archive_start(member) != start {
            break;
        }
        if !*is_queued {
            *is_queued = true;
            pending.push(member);
        }
    }
}
fn hashed<'link>(keys: &NameHashKeys, name: &'link [u8], meta: Option<&GsymMeta>) -> (&'link [u8], u64, u64) {
    let confirm = meta.map_or_else(|| name_confirm(keys, name), |meta| meta.c);
    (name, confirm, meta.map_or_else(|| name_bytes_hash(name), |meta| meta.h))
}
fn discover<'link, R: Fn(&[u8]) -> Option<&'link [u8]>>(
    view: ExtractionView<'_, 'link>,
    keys: &NameHashKeys,
    rename: &R,
    queries: &mut QueryNames<'link>,
    wrapped: &mut Vec<(&'link [u8], u64)>,
    mut add: impl FnMut(u64, u64, usize),
) {
    references(view, keys, |name, meta| {
        let named = hashed(keys, name, meta);
        if queries.insert(named.0, named.1) {
            follow(keys, rename, wrapped, named, &mut add);
        }
    });
}
/// Look for the providers of a new name.
fn follow<'link, R: Fn(&[u8]) -> Option<&'link [u8]>>(
    keys: &NameHashKeys,
    rename: &R,
    wrapped: &mut Vec<(&'link [u8], u64)>,
    (name, confirm, hash): (&'link [u8], u64, u64),
    mut add: impl FnMut(u64, u64, usize),
) {
    // Both spellings are needed for conservative COMMON and --wrap closure.
    add(hash, confirm, name.len());
    if let Some(renamed) = rename(name) {
        let confirm = name_confirm(keys, renamed);
        wrapped.push((renamed, confirm));
        add(name_bytes_hash(renamed), confirm, renamed.len());
    }
}
