//! The first of many shared libraries that defines a name, as
//! `bald_dynamic::first_definition` finds it by asking each in turn. Enough
//! names in enough libraries are answered from an index instead.
#![forbid(unsafe_code)]
pub mod imports;
pub mod mention;
pub mod request;
use bald_dso_definitions::{DsoSym, name_hash};
use bald_dynamic::{SharedObject, first_definition};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// Asking fewer times than this costs less than considering an index.
const MIN_PROBES: usize = 1 << 21;
/// Adding a key to the index costs about as much as asking this many libraries.
const PROBES_PER_KEY: usize = 8;

pub struct FirstDefinitions<'a, 'link> {
    dsos: Vec<&'a SharedObject<'link>>,
    /// Each run of libraries' keys, with the first library that has each.
    index: Option<Vec<FxHashMap<&'a [u8], u32>>>,
}

#[inline]
fn add_key<'a, T>(first: &mut FxHashMap<&'a [u8], T>, key: &'a [u8], index: T) {
    first.entry(key).or_insert(index);
}

/// Note library `index` for each of its keys that no earlier library has.
fn add_keys<'a>(first: &mut FxHashMap<&'a [u8], u32>, dso: &'a SharedObject<'_>, index: u32) {
    for &key in dso.keys() {
        add_key(first, key, index);
    }
}

impl<'a, 'link> FirstDefinitions<'a, 'link> {
    /// Number of keys that would go into an index, if one is warranted.
    fn index_size(par: &bald_par::Par, dsos: &[&SharedObject<'_>], names: usize) -> Option<usize> {
        let probes = names.saturating_mul(dsos.len());
        if probes < MIN_PROBES {
            return None;
        }
        let count = par.iter(dsos).map(|dso| dso.key_count()).sum::<usize>();
        (count.saturating_mul(PROBES_PER_KEY) < probes).then_some(count)
    }

    /// For about `names` questions about `dsos`.
    pub fn new(par: &bald_par::Par, dsos: Vec<&'a SharedObject<'link>>, names: usize) -> Self {
        let indexed = Self::index_size(par, &dsos, names).is_some();
        Self::build(par, dsos, indexed)
    }

    fn build(par: &bald_par::Par, dsos: Vec<&'a SharedObject<'link>>, indexed: bool) -> Self {
        let index = indexed.then(|| {
            // A lookup asks each run, so a wide pool does not get one each.
            let run = dsos.len().div_ceil(rayon::current_num_threads().min(8));
            par.chunks(&dsos, run)
                .enumerate()
                .map(|(at, dsos)| {
                    // Libraries can export the same names. Bound the initial reservation
                    // for each run and let the map grow if most keys are distinct.
                    let capacity = dsos.iter().map(|dso| dso.key_count()).sum::<usize>().min(16_384);
                    let mut first = FxHashMap::with_capacity_and_hasher(capacity, Default::default());
                    for (offset, dso) in dsos.iter().enumerate() {
                        add_keys(&mut first, dso, (at * run + offset) as u32);
                    }
                    first
                })
                .collect()
        });
        Self { dsos, index }
    }

    fn key(index: &[FxHashMap<&[u8], u32>], name: &[u8]) -> Option<usize> {
        index.iter().find_map(|first| first.get(name)).map(|&at| at as usize)
    }

    /// Whether any library has the key `name`.
    pub fn has_key(&self, name: &[u8]) -> bool {
        match &self.index {
            Some(index) => Self::key(index, name).is_some(),
            None => {
                let defines = bald_dso_definitions::Definitions::provides(name);
                self.dsos.iter().any(|dso| defines(&dso.defs))
            }
        }
    }

    /// The first library that defines `name`, by its place, and the definition.
    pub fn get(&self, name: &[u8]) -> Option<(usize, &'link DsoSym<'link>)> {
        match &self.index {
            // A default version (`name@@V`) is not a key.
            Some(index) if !name.windows(2).any(|pair| pair == b"@@") => {
                let at = Self::key(index, name)?;
                Some((at, *self.dsos[at].definition(name)?))
            }
            _ => first_definition(self.dsos.iter().copied().enumerate(), name),
        }
    }

    /// Return the spelling for regular-symbol lookup only when no library
    /// provides the requested version, either by default or by exact key.
    pub fn missing_version(&self, name: &[u8], version: &[u8]) -> Option<Vec<u8>> {
        // Consult the index first when present. Without one, most imports
        // bind to the default and need no temporary name at all.
        if self.index.is_none() && self.default_matches(name, version) {
            return None;
        }
        let key = [name, b"@", version].concat();
        let found = self.has_key(&key) || (self.index.is_some() && self.default_matches(name, version));
        (!found).then_some(key)
    }

    fn default_matches(&self, name: &[u8], version: &[u8]) -> bool {
        // Literal @@ requests can also bind through the base definition.
        if name.contains(&b'@') && name.windows(2).any(|pair| pair == b"@@") {
            return self.dsos.iter().any(|dso| dso.definition(name).is_some_and(|sym| sym.version == Some(version)));
        }
        let hash = name_hash(name);
        self.dsos.iter().any(|dso| dso.defs.version_of_with(name, || hash).matches(version))
    }

    /// The libraries, in order.
    pub fn libraries(&self) -> impl Iterator<Item = &'a SharedObject<'link>> + '_ {
        self.dsos.iter().copied()
    }

    pub fn library_count(&self) -> usize {
        self.dsos.len()
    }

    /// Whether the index answers, so that a question costs the same however
    /// many libraries there are.
    pub fn is_indexed(&self) -> bool {
        self.index.is_some()
    }
}
