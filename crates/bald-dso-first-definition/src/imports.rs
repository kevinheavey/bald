//! Answer the shared libraries' own imports before paying for an index.
use crate::FirstDefinitions;
use bald_dso_definitions::Definitions;
use bald_dynamic::SharedObject;
use bald_par::{Par, ParIteratorExt};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Named dependencies are witnesses only. A miss or duplicate SONAME
/// leaves the ordinary search over the whole provider list available.
pub struct Providers<'a, 'link> {
    by_name: FxHashMap<&'a [u8], &'a SharedObject<'link>>,
    lld: bool,
}

impl<'a, 'link> FirstDefinitions<'a, 'link> {
    /// Prepare the shared-library diagnostic pass. Return None only when
    /// the provider lists already account for every strong import.
    pub fn for_imports(
        par: &Par,
        dsos: Vec<&'a SharedObject<'link>>,
        kept: &[&SharedObject<'link>],
        lld: bool,
    ) -> Option<(Self, Providers<'a, 'link>)> {
        let names = kept.iter().map(|dso| dso.strong_undefs.len()).sum();
        if names == 0 {
            return None;
        }
        let by_name = dsos.iter().copied().map(|dso| (dso.soname.as_slice(), dso)).collect();
        let providers = Providers { by_name, lld };
        let size = Self::index_size(par, &dsos, names);
        if let Some(keys) = size
            && names <= keys / 4
            && providers.covered(par, kept, &dsos, keys, names)
        {
            return None;
        }
        Some((Self::build(par, dsos, size.is_some()), providers))
    }
}

impl<'a, 'link> Providers<'a, 'link> {
    pub fn direct(&self, dso: &SharedObject, count: usize) -> Vec<&'a SharedObject<'link>> {
        dso.needed.iter().take(count).filter_map(|&dep| self.by_name.get(dep).copied()).collect()
    }

    pub fn answers_version(&self, name: &[u8], file: &[u8], version: &[u8]) -> bool {
        let provider = self.by_name.get(file);
        // LLD 23 ignores a version need naming an absent library.
        // An empty version stands for an index without a need.
        if self.lld && !version.is_empty() && provider.is_none() {
            return true;
        }
        // Literal @@ requests have separate default-version rules.
        !name.contains(&b'@') && provider.is_some_and(|d| d.defs.version_of(name).matches(version))
    }

    fn covered(
        &self,
        par: &Par,
        kept: &[&SharedObject<'link>],
        dsos: &[&SharedObject<'link>],
        keys: usize,
        names: usize,
    ) -> bool {
        // Budget two probes per key for direct dependencies and another
        // two for misses. Reaching the index threshold requires both an
        // import and a provider.
        let budget = keys.saturating_mul(2);
        let direct_count = (budget / names).min(16);
        let limit = budget / dsos.len();
        let searches = AtomicUsize::new(0);
        par.iter(kept)
            .map_par(|par, dso| {
                if dso.strong_undefs.is_empty() {
                    return true;
                }
                let direct = self.direct(dso, direct_count);
                par.iter(&dso.strong_undefs).all(|&(name, version)| {
                    let key;
                    let spelling = if let Some(v) = version {
                        if self.answers_version(name, v.file, v.name) {
                            return true;
                        }
                        key = [name, b"@", v.name].concat();
                        &key[..]
                    } else {
                        name
                    };
                    // Index lookup reads enumerated keys. A stale GNU hash
                    // can disagree, so require a match in the key list too.
                    let listed = Definitions::lists_key(spelling, version.is_some());
                    let matches = |d: &&SharedObject<'link>| listed(&d.defs);
                    if version.is_none() && direct.iter().any(&matches) {
                        return true;
                    }
                    searches.fetch_add(1, Ordering::Relaxed) < limit && dsos.iter().any(matches)
                })
            })
            .all(|x| x)
    }
}
