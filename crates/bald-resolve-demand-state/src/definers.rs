//! Which shared libraries define a name, remembered across demand queries.
//!
//! GNU --as-needed demand asks, per candidate reference, whether any library
//! before the one under query defines the name, which can be hundreds of
//! thousands of questions. A library recorded here is trusted only while it
//! is the same library (by source identity) at the same position and its
//! definitions are unedited.
use bald_dynamic::SharedObject;
use bald_par::{Mutex, Par};
use rayon::iter::ParallelIterator;
use rustc_hash::{FxHashMap, FxHashSet};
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
#[derive(Default)]
pub struct Definers {
    names: Mutex<FxHashMap<Box<[u8]>, Entry>>,
    /// Entries over every library, shown to a query or not, found ahead of
    /// the first question about their names.
    prepared: Mutex<FxHashMap<Box<[u8]>, Entry>>,
}

impl Definers {
    /// The libraries that define `name` (among the first `covered` inputs)
    /// and that the first query to ask about it sees: `library` gives the
    /// library it sees at an input, and `libraries` all of them.
    pub fn of<'a, 'link: 'a, I: Iterator<Item = (usize, &'a SharedObject<'link>)>>(
        &self,
        name: &[u8],
        covered: usize,
        library: impl Fn(usize) -> Option<&'a SharedObject<'link>>,
        libraries: impl FnOnce() -> I,
    ) -> Entry {
        if let Some(entry) = self.names.with(|names| names.get(name).cloned()) {
            return entry;
        }
        let found = match self.prepared.with(|prepared| prepared.remove(name)) {
            Some(prepared) => (prepared.1.iter().copied())
                .filter(|&(index, identity)| library(index).is_some_and(|dso| dso.source_identity() == identity))
                .collect(),
            None => {
                let hash = bald_dso_definitions::name_hash(name);
                libraries()
                    .filter(|(_, dso)| dso.defs.contains_key_hashed(name, hash))
                    .map(|(index, dso)| (index, dso.source_identity()))
                    .collect()
            }
        };
        let entry: Entry = Arc::new((covered, found));
        self.names.with(|names| names.entry(name.into()).or_insert(entry).clone())
    }

    /// Search `libraries`, every library of the first `covered` inputs, for
    /// the `wanted` names nobody has asked about yet, in parallel. None of
    /// the libraries may have edited definitions.
    pub fn prepare(&self, par: &Par, wanted: &[&[u8]], covered: usize, libraries: &[(usize, &SharedObject<'_>)]) {
        let mut fresh: Vec<&[u8]> = wanted.to_vec();
        fresh.sort_unstable();
        fresh.dedup();
        self.names.with(|names| fresh.retain(|&name| !names.contains_key(name)));
        self.prepared.with(|prepared| fresh.retain(|&name| !prepared.contains_key(name)));
        if fresh.is_empty() {
            return;
        }
        let found: Vec<(Box<[u8]>, Entry)> = (par.iter(&fresh))
            .map(|&name| {
                let hash = bald_dso_definitions::name_hash(name);
                let found = (libraries.iter())
                    .filter(|(_, dso)| dso.defs.contains_key_hashed(name, hash))
                    .map(|&(index, dso)| (index, dso.source_identity()))
                    .collect();
                (name.into(), Arc::new((covered, found)))
            })
            .collect();
        self.prepared.with(|prepared| prepared.extend(found));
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
