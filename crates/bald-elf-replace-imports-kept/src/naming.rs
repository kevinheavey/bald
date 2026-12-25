//! The inputs that name each global name.
use bald_elf_replace_inputs::Shelf;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// A name's length and hashes, as the cache records them.
type Key = (u32, u64, u64);

/// By the records of the link: the paths of the inputs that use or define each name, in shards that were each filled on a
/// core of their own. (A Rust link has some million of them.)
pub(super) struct Naming<'a>(Vec<FxHashMap<Key, Vec<&'a str>>>);

const SHARDS: usize = 64;

fn shard(key: &Key) -> usize {
    key.2 as usize % SHARDS
}

impl<'a> Naming<'a> {
    /// All but the inputs that `skipped` tells.
    pub(super) fn new(
        par: &bald_par::Par,
        shelf: &'a Shelf<'_, '_, '_>,
        skipped: &(dyn Fn(&str) -> bool + Sync),
    ) -> Self {
        let entries: Vec<_> = shelf.loaded.index.iter().collect();
        let runs: Vec<Vec<Vec<(Key, &'a str)>>> = (par.chunks(&entries, 256))
            .map(|entries| {
                let mut shards = vec![Vec::new(); SHARDS];
                for &(path, entry) in entries {
                    let Some(path) = std::str::from_utf8(path).ok().filter(|path| !skipped(path)) else { continue };
                    for meta in entry.meta() {
                        let key = (meta.len, meta.h, meta.c);
                        shards[shard(&key)].push((key, path));
                    }
                }
                shards
            })
            .collect();
        let fill = |shard: usize| {
            let mut naming: FxHashMap<Key, Vec<&'a str>> = FxHashMap::default();
            for &(key, path) in runs.iter().flat_map(|run| &run[shard]) {
                naming.entry(key).or_default().push(path);
            }
            naming
        };
        Self(par.into_iter(0..SHARDS).map(fill).collect())
    }

    pub(super) fn get(&self, key: &Key) -> Option<&Vec<&'a str>> {
        self.0[shard(key)].get(key)
    }
}
