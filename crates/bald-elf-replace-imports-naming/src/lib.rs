//! The inputs that name each global name.
use bald_elf_replace_inputs::Shelf;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// A name's length and hashes, as the cache records them.
type Key = (u32, u64, u64);

/// By the records of the link: the paths of the inputs that use or define each name, in shards that were each filled on a
/// core of their own. (A Rust link has some million of them.)
pub struct Naming<'a>(Vec<FxHashMap<Key, Vec<&'a str>>>);

const SHARDS: usize = 64;

fn shard(key: &Key) -> usize {
    key.2 as usize % SHARDS
}

impl<'a> Naming<'a> {
    /// `known` has the names of an input for which the records of the link do not count.
    pub fn new(
        par: &bald_par::Par,
        shelf: &'a Shelf<'_, '_, '_>,
        known: &(dyn Fn(&str) -> Option<Vec<Key>> + Sync),
    ) -> Self {
        let entries: Vec<_> = shelf.loaded.index.iter().collect();
        let runs: Vec<Vec<Vec<(Key, &'a str)>>> = (par.chunks(&entries, 256))
            .map(|entries| {
                let mut shards = vec![Vec::new(); SHARDS];
                for &(path, entry) in entries {
                    let Ok(path) = std::str::from_utf8(path) else { continue };
                    let mut name = |key: Key| shards[shard(&key)].push((key, path));
                    match known(path) {
                        Some(names) => names.into_iter().for_each(&mut name),
                        None => entry.meta().iter().for_each(|meta| name((meta.len, meta.h, meta.c))),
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

    /// The inputs that name `key`.
    pub fn get(&self, key: &Key) -> Option<&Vec<&'a str>> {
        self.0[shard(key)].get(key)
    }
}
