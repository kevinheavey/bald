//! Look up library export candidates in definition and reference order.
//! Check which default versions of an executable a library can nominate.
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::GlobalId;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, Ordering};

/// Look up `foo@V` library definitions for executable `foo@@V` symbols.
/// Probe the indexes directly for a few requests, even for large libraries.
/// For many requests, bound the number of probes by scanning the keys once.
pub struct VersionDefinitions<'a, 'link> {
    dsos: &'a [SharedObject<'link>],
    matches: Option<FxHashSet<&'link [u8]>>,
}

impl<'a, 'link> VersionDefinitions<'a, 'link> {
    pub fn new(
        par: &bald_par::Par,
        dsos: &'a [SharedObject<'link>],
        defaults: impl ExactSizeIterator<Item = (&'link [u8], &'link [u8])>,
    ) -> Self {
        let probes = defaults.len().saturating_mul(dsos.len());
        if probes <= 512 {
            return Self { dsos, matches: None };
        }
        let keys = dsos.iter().map(|dso| dso.defs.len()).sum::<usize>();
        let matches = (probes > keys / 4).then(|| {
            // For a large key list, store only requested versions. An
            // unversioned definition cannot answer the single-@ lookup.
            let wanted = (keys > defaults.len()).then(|| defaults.collect::<FxHashSet<_>>());
            par.iter(dsos)
                .flat_map_iter(|dso| dso.defs.keys().copied())
                .filter(|&key| match &wanted {
                    None => key.contains(&b'@'),
                    Some(wanted) => key
                        .iter()
                        .position(|&b| b == b'@')
                        .is_some_and(|at| wanted.contains(&(&key[..at], &key[at + 1..]))),
                })
                .collect()
        });
        Self { dsos, matches }
    }

    /// Ask only about the single-@ spelling of a default supplied to `new`.
    pub fn contains(&self, alias: &[u8]) -> bool {
        match &self.matches {
            Some(versions) => versions.contains(alias),
            None => self.dsos.iter().any(|dso| dso.defs.contains_key(alias)),
        }
    }
}

pub fn collect(
    par: &bald_par::Par,
    dsos: &[SharedObject<'_>],
    needed: &[SharedObject<'_>],
    // A name, with its cached confirmation hash when it is a definition.
    (keys, lookup): (&bald_input_name::NameHashKeys, impl Fn(&[u8], Option<u64>) -> Option<GlobalId> + Sync),
    native: impl Fn(GlobalId) -> bool + Sync,
    defaults: Option<&rustc_hash::FxHashMap<Vec<u8>, GlobalId>>,
) -> (Vec<Option<GlobalId>>, bool) {
    if rayon::current_num_threads() == 1 {
        let capacity = dsos.iter().chain(needed).map(|library| library.defs.len() + library.refs.len()).sum();
        let mut found = Vec::with_capacity(capacity);
        let mut regular = false;
        for library in dsos.iter().chain(needed) {
            // The versioned path resolves spellings without using cached hashes.
            let confirms = if defaults.is_none() { library.defs.confirms(par, keys) } else { None };
            for (at, &name) in library.defs.keys().enumerate() {
                let confirm = confirms.map(|hashes| hashes[at]);
                let id = defaults
                    .map_or_else(|| lookup(name, confirm), |defaults| definition(library, name, &lookup, defaults));
                regular = regular || id.is_some_and(&native);
                found.push(id);
            }
            for reference in &library.refs {
                if reference.kind != DsoRefKind::Needed {
                    let id = lookup(reference.name, None);
                    regular = regular || id.is_some_and(&native);
                    found.push(id);
                }
            }
        }
        (found, regular)
    } else if let Some(defaults) = defaults {
        let regular = AtomicBool::new(false);
        let found = par
            .iter(dsos)
            .chain(par.iter(needed))
            .flat_map_iter(|library| {
                library.defs.keys().map(|name| definition(library, name, &lookup, defaults)).chain(
                    library
                        .refs
                        .iter()
                        .filter(|reference| reference.kind != DsoRefKind::Needed)
                        .map(|reference| lookup(reference.name, None)),
                )
            })
            .map(|id| {
                if id.is_some_and(&native) {
                    regular.store(true, Ordering::Relaxed);
                }
                id
            })
            .collect();
        (found, regular.into_inner())
    } else {
        let regular = AtomicBool::new(false);
        let candidates = bald_dynamic::export_candidates(par, (dsos, needed), keys);
        let found = par
            .iter(&candidates)
            .map(|&(name, confirm)| {
                let id = lookup(name, confirm);
                if id.is_some_and(&native) {
                    regular.store(true, Ordering::Relaxed);
                }
                id
            })
            .collect();
        (found, regular.into_inner())
    }
}

// BFD enters a DSO's default as the plain key, while a nondefault uses
// the single-@ key. An executable's default can override either spelling.
fn definition(
    library: &SharedObject<'_>,
    name: &[u8],
    lookup: &impl Fn(&[u8], Option<u64>) -> Option<GlobalId>,
    defaults: &rustc_hash::FxHashMap<Vec<u8>, GlobalId>,
) -> Option<GlobalId> {
    // A library record matters only if the program can override this
    // spelling. Keep the actual definition lookup for a possible match.
    let exact = lookup(name, None);
    if exact.is_none() && defaults.is_empty() {
        return None;
    }
    let Some(at) = name.iter().position(|&byte| byte == b'@') else { return exact };
    let id = exact.or_else(|| defaults.get(name).copied())?;
    let symbol = library.defs.get(name)?;
    if library.defs.get(&name[..at]).is_some_and(|default| default.version == symbol.version) {
        return None;
    }
    Some(id)
}

#[cfg(test)]
mod tests;
