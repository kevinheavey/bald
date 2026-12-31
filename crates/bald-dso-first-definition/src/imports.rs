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
            && names <= keys / 3
            && providers.covered(par, kept, &dsos, keys, names)
        {
            return None;
        }
        Some((Self::build(par, dsos, size.is_some()), providers))
    }
}

const MAX_DIRECT: usize = 64;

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

    // When many names need checking, scan direct dependencies only if
    // the probes look cheaper than building an index. The prime
    // stride avoids always trying the same names in power-of-two batches.
    // The sample decides whether to try. Every name still needs a witness.
    fn nearby(&self, kept: &[&SharedObject<'link>], names: usize, dense: bool) -> bool {
        const STRIDE: usize = 251;
        let imports = kept.iter().flat_map(|dso| dso.strong_undefs.iter().map(move |u| (dso, u)));
        // Budget five misses per sampled name. A hit at position zero
        // costs no misses. Charge the full window for a failed search.
        let mut budget = names.div_ceil(STRIDE) * 5;
        for (dso, &(name, version)) in imports.step_by(STRIDE) {
            if let Some(v) = version {
                if dense && !self.answers_version(name, v.file, v.name) {
                    return false;
                }
                continue;
            }
            let listed = Definitions::lists_key(name, false);
            let at = dso
                .needed
                .iter()
                .take(MAX_DIRECT)
                .position(|&lib| self.by_name.get(lib).is_some_and(|d| listed(&d.defs)));
            let misses = match at {
                Some(at) => at,
                None if dense => return false,
                None => MAX_DIRECT,
            };
            if misses > budget {
                return false;
            }
            budget -= misses;
        }
        true
    }

    fn covered(
        &self,
        par: &Par,
        kept: &[&SharedObject<'link>],
        dsos: &[&SharedObject<'link>],
        keys: usize,
        names: usize,
    ) -> bool {
        // For denser requests, even a few full searches can cost more
        // than building the index. Require a direct answer for every sample.
        let dense = names > keys / 4;
        let nearby = self.nearby(kept, names, dense);
        if dense && !nearby {
            return false;
        }
        // Reaching the index threshold requires both an import and a
        // provider. Budget two probes per key for full searches.
        let budget = keys.saturating_mul(2);
        let direct_count = if nearby { MAX_DIRECT } else { (budget / names).min(16) };
        let limit = budget / dsos.len();
        let searches = AtomicUsize::new(0);
        par.iter(kept)
            .map_par(|par, dso| {
                if dso.strong_undefs.is_empty() {
                    return true;
                }
                let direct = self.direct(dso, direct_count);
                // Each chunk can move a likely witness forward without
                // changing the order used to choose the first definition.
                par.chunks(&dso.strong_undefs, 512)
                    .map_with(direct, |ordered, chunk| {
                        chunk.iter().all(|&(name, version)| {
                            if let Some(v) = version {
                                if self.answers_version(name, v.file, v.name) {
                                    return true;
                                }
                                if searches.fetch_add(1, Ordering::Relaxed) >= limit {
                                    return false;
                                }
                                let key = [name, b"@", v.name].concat();
                                let listed = Definitions::lists_key(&key, true);
                                return dsos.iter().any(|d| listed(&d.defs));
                            }
                            // A stale GNU hash can disagree with the index. Require
                            // a match in the key list too.
                            let listed = Definitions::lists_key(name, false);
                            let matches = |d: &&SharedObject<'link>| listed(&d.defs);
                            if let Some(at) = ordered.iter().position(&matches) {
                                if at > 0 {
                                    ordered.swap(at / 2, at);
                                }
                                return true;
                            }
                            searches.fetch_add(1, Ordering::Relaxed) < limit && dsos.iter().any(matches)
                        })
                    })
                    .all(|covered| covered)
            })
            .all(|x| x)
    }
}
