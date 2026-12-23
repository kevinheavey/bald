//! Which shared libraries define a name, remembered across demand queries.
//!
//! GNU --as-needed demand asks, per candidate reference, whether any library
//! before the one under query defines the name, which can be hundreds of
//! thousands of questions. A library recorded here is trusted only while it
//! is the same library (by source identity) at the same position and its
//! definitions are unedited.
use bald_dynamic::SharedObject;
use bald_par::{Mutex, Par};
use hashbrown::HashTable;
use rayon::iter::ParallelIterator;
use rustc_hash::FxHashSet;
use std::sync::Arc;

/// The libraries defining one name, as (input position, source identity),
/// and how many inputs the search covered.
pub type Entry = Arc<(usize, Box<[(usize, usize)]>)>;

/// The (library, slot) names a kept library before the library's visit defines.
/// While visits only move on and shown libraries stay shown, they stay so.
pub type Settled = FxHashSet<(usize, usize)>;
/// How many of a library's candidates to look up ahead after `asked` of them
/// left it unneeded: most needed libraries show it within a few.
pub fn lookahead(asked: usize) -> usize {
    match asked {
        8 => 128,
        136 => 1024,
        _ if asked >= 1160 && (asked - 1160).is_multiple_of(4096) => 4096,
        _ => 0,
    }
}
/// Entries by name, under the hash libraries are searched with.
#[derive(Default)]
struct Names(HashTable<(u32, Box<[u8]>, Entry)>);
impl Names {
    fn spread(hash: u32) -> u64 {
        u64::from(hash).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }
    fn get(&self, hash: u32, name: &[u8]) -> Option<&Entry> {
        self.0.find(Self::spread(hash), |entry| entry.0 == hash && *entry.1 == *name).map(|entry| &entry.2)
    }
    /// The name's entry, `entry` if it had none.
    fn insert(&mut self, hash: u32, name: Box<[u8]>, entry: Entry) -> &Entry {
        let same = |prior: &(u32, Box<[u8]>, Entry)| prior.0 == hash && prior.1 == name;
        let place = self.0.entry(Self::spread(hash), same, |prior| Self::spread(prior.0));
        &place.or_insert((hash, name, entry)).into_mut().2
    }
    fn remove(&mut self, hash: u32, name: &[u8]) -> Option<(Box<[u8]>, Entry)> {
        let found = self.0.find_entry(Self::spread(hash), |entry| entry.0 == hash && *entry.1 == *name).ok()?;
        let ((_, name, entry), _) = found.remove();
        Some((name, entry))
    }
}

#[derive(Default)]
pub struct Definers {
    names: Mutex<Names>,
    /// Entries over every library, shown to a query or not, found ahead of
    /// the first question about their names.
    prepared: Mutex<Names>,
}

impl Definers {
    /// The libraries that define `name` (among the first `covered` inputs)
    /// and that the first query to ask about it sees: `library` gives the
    /// library it sees at an input, and `libraries` all of them. `hash` is
    /// the name's [`bald_dso_definitions::name_hash`].
    pub fn of<'a, 'link: 'a, I: Iterator<Item = (usize, &'a SharedObject<'link>)>>(
        &self,
        (name, hash): (&[u8], u32),
        covered: usize,
        library: impl Fn(usize) -> Option<&'a SharedObject<'link>>,
        libraries: impl FnOnce() -> I,
    ) -> Entry {
        if let Some(entry) = self.names.with(|names| names.get(hash, name).cloned()) {
            return entry;
        }
        let (name, entry) = match self.prepared.with(|prepared| prepared.remove(hash, name)) {
            Some((name, prepared)) => {
                let seen = |&(index, identity): &(usize, usize)| {
                    library(index).is_some_and(|dso| dso.source_identity() == identity)
                };
                if prepared.0 == covered && prepared.1.iter().all(seen) {
                    (name, prepared)
                } else {
                    (name, Arc::new((covered, prepared.1.iter().copied().filter(seen).collect())))
                }
            }
            None => {
                let found = libraries()
                    .filter(|(_, dso)| dso.defs.contains_key_hashed(name, hash))
                    .map(|(index, dso)| (index, dso.source_identity()))
                    .collect();
                (name.into(), Arc::new((covered, found)))
            }
        };
        self.names.with(|names| names.insert(hash, name, entry).clone())
    }

    /// Search `libraries`, every library of the first `covered` inputs, for
    /// the `wanted` names nobody has asked about yet, in parallel. None of
    /// the libraries may have edited definitions.
    pub fn prepare(&self, par: &Par, wanted: &[&[u8]], covered: usize, libraries: &[(usize, &SharedObject<'_>)]) {
        let mut fresh: Vec<(u32, &[u8])> =
            wanted.iter().map(|&name| (bald_dso_definitions::name_hash(name), name)).collect();
        let known = |names: &Names, &(hash, name): &(u32, &[u8])| names.get(hash, name).is_some();
        self.names.with(|names| fresh.retain(|name| !known(names, name)));
        self.prepared.with(|prepared| fresh.retain(|name| !known(prepared, name)));
        if fresh.is_empty() {
            return;
        }
        let found: Vec<(u32, Box<[u8]>, Entry)> = (par.iter(&fresh))
            .map(|&(hash, name)| {
                let found = (libraries.iter())
                    .filter(|(_, dso)| dso.defs.contains_key_hashed(name, hash))
                    .map(|&(index, dso)| (index, dso.source_identity()))
                    .collect();
                (hash, name.into(), Arc::new((covered, found)))
            })
            .collect();
        self.prepared.with(|prepared| {
            for (hash, name, entry) in found {
                prepared.insert(hash, name, entry);
            }
        });
    }
}

/// Whether `dso`, at input `index`, defines `name`, from `entry` when the
/// entry can vouch for this library, else by asking it.
pub fn defines(entry: &Entry, index: usize, dso: &SharedObject<'_>, name: &[u8], hash: u32) -> bool {
    let (covered, found) = &**entry;
    if dso.defs.is_edited() || index >= *covered {
        return dso.defs.contains_key_hashed(name, hash);
    }
    match found.binary_search_by_key(&index, |&(at, _)| at) {
        Ok(at) if found[at].1 == dso.source_identity() => true,
        Ok(_) => dso.defs.contains_key_hashed(name, hash),
        Err(_) => false,
    }
}

/// The libraries `dso` gives (by input position) that define `name`, for an
/// `entry` covering them all when none of them has edited definitions: those
/// it recorded, in input order.
pub fn vouched<'a, 'link: 'a>(
    entry: &Entry,
    dso: impl Fn(usize) -> Option<&'a SharedObject<'link>>,
    name: &[u8],
    hash: u32,
) -> Vec<(usize, &'a SharedObject<'link>)> {
    (entry.1.iter())
        .filter_map(|&(at, identity)| {
            let dso = dso(at)?;
            (dso.source_identity() == identity || dso.defs.contains_key_hashed(name, hash)).then_some((at, dso))
        })
        .collect()
}
