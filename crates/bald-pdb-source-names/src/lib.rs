#![forbid(unsafe_code)]

//! The source files a link's modules name, each path kept once.
//!
//! Modules share most of their headers: Chromium's 24,000 name 60,000 files
//! tens of millions of times. A string for each took more of its PDB than the
//! line tables that name them.

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// A path's place among [`Names`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SourceId(u32);

#[derive(Default)]
struct Table {
    ids: FxHashMap<Box<str>, SourceId>,
    names: Vec<Box<str>>,
}

type PathOf<'p> = dyn Fn(&[u8]) -> String + Sync + 'p;

/// Paths as modules are read. An object's spelling of a path is looked up in
/// the worker's own cache, and only a new one in the link's table.
pub struct Interner<'a, 'p> {
    caches: Vec<bald_par::Mutex<FxHashMap<&'a [u8], SourceId>>>,
    table: bald_par::Mutex<Table>,
    /// The path a spelling stands for in the PDB.
    path: Box<PathOf<'p>>,
}

impl<'a, 'p> Interner<'a, 'p> {
    pub fn new(path: impl Fn(&[u8]) -> String + Sync + 'p) -> Self {
        Self {
            // One more for a thread outside the pool.
            caches: (0..=rayon::current_num_threads()).map(|_| Default::default()).collect(),
            table: Default::default(),
            path: Box::new(path),
        }
    }

    pub fn intern(&self, spelling: &'a [u8]) -> SourceId {
        let worker = rayon::current_thread_index().map_or(0, |index| 1 + index % (self.caches.len() - 1));
        let cache = &self.caches[worker];
        if let Some(id) = cache.with(|cache| cache.get(spelling).copied()) {
            return id;
        }
        let path = (self.path)(spelling).into_boxed_str();
        let id = self.table.with(|table| {
            if let Some(&id) = table.ids.get(&path) {
                return id;
            }
            let id = SourceId(u32::try_from(table.names.len()).expect("fewer source files than bytes in memory"));
            table.names.push(path.clone());
            table.ids.insert(path, id);
            id
        });
        cache.with(|cache| cache.insert(spelling, id));
        id
    }

    pub fn finish(self) -> Names {
        Names(self.table.into_inner().names)
    }
}

/// Each path, by its ID. Which has which depends on the workers' timing:
/// what is written must follow [`Names::first_uses`].
#[derive(Default)]
pub struct Names(Vec<Box<str>>);

impl Names {
    pub fn get(&self, id: SourceId) -> &str {
        &self.0[id.0 as usize]
    }

    /// Each path that `modules` name, in the order they first do, with the
    /// module and the place in its list.
    pub fn first_uses<M: AsRef<[SourceId]> + Sync>(
        &self,
        par: &bald_par::Par,
        modules: &[M],
    ) -> Vec<(usize, usize, SourceId)> {
        const NONE: u64 = u64::MAX;
        let first: Vec<AtomicU64> = self.0.iter().map(|_| AtomicU64::new(NONE)).collect();
        par.iter(modules).enumerate().for_each(|(module, ids)| {
            for (at, id) in ids.as_ref().iter().enumerate() {
                let (slot, use_) = (&first[id.0 as usize], (module as u64) << 32 | at as u64);
                // Most are an earlier module's: do not take the line for those.
                if slot.load(Relaxed) > use_ {
                    slot.fetch_min(use_, Relaxed);
                }
            }
        });
        let mut uses: Vec<(usize, usize, SourceId)> = (0u32..)
            .zip(first)
            .map(|(id, first)| (first.into_inner(), SourceId(id)))
            .filter(|&(first, _)| first != NONE)
            .map(|(first, id)| ((first >> 32) as usize, first as u32 as usize, id))
            .collect();
        uses.sort_unstable_by_key(|&(module, at, _)| (module, at));
        uses
    }

    /// A table by ID, with `empty` for each path that `entries` lack.
    pub fn table<T: Clone>(&self, empty: T, entries: impl IntoIterator<Item = (SourceId, T)>) -> ByName<T> {
        let mut table = vec![empty; self.0.len()];
        for (id, value) in entries {
            table[id.0 as usize] = value;
        }
        ByName(table)
    }
}

/// A value for each path.
pub struct ByName<T>(Vec<T>);

impl<T: Copy> ByName<T> {
    pub fn get(&self, id: SourceId) -> T {
        self.0[id.0 as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::Interner;
    use rayon::prelude::*;

    #[test]
    fn paths_are_kept_once_and_follow_their_first_uses() {
        let spellings: Vec<Vec<Vec<u8>>> = (0..200usize)
            .map(|module| {
                (0..50).map(|at| format!("{}/h{}", ["a", "A"][at % 2], (module * 7 + at * 3) % 90).into()).collect()
            })
            .collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            // Two spellings of a path are one.
            let interner = Interner::new(|name| String::from_utf8_lossy(name).to_lowercase());
            let ids: Vec<Vec<_>> =
                par.iter(&spellings).map(|module| module.iter().map(|name| interner.intern(name)).collect()).collect();
            let names = interner.finish();
            let mut expected: Vec<(usize, usize, String)> = Vec::new();
            for (module, spelled) in spellings.iter().enumerate() {
                for (at, name) in spelled.iter().enumerate() {
                    let path = String::from_utf8_lossy(name).to_lowercase();
                    assert_eq!(names.get(ids[module][at]), path);
                    if !expected.iter().any(|(_, _, known)| *known == path) {
                        expected.push((module, at, path));
                    }
                }
            }
            let uses = names.first_uses(par, &ids);
            let found: Vec<_> = uses.iter().map(|&(module, at, id)| (module, at, names.get(id).to_owned())).collect();
            assert_eq!(found, expected);
            let table = names.table(usize::MAX, uses.iter().enumerate().map(|(rank, &(_, _, id))| (id, rank)));
            assert!(uses.iter().enumerate().all(|(rank, &(_, _, id))| table.get(id) == rank));
        });
    }
}
