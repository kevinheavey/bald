//! What the kept libraries define, and which demands that settles.
use crate::DemandState;
use bald_dso_definitions::{Definitions, DsoSym};
use bald_dynamic::SharedObject;
use bald_input_types::DsoId;
use bald_name_table::KeyedSet;
use rayon::iter::ParallelIterator;

/// The kept libraries' definitions by name, once asking each library in turn
/// has cost more than gathering them.
#[derive(Default)]
pub struct Provided<'link> {
    names: Option<KeyedSet<&'link [u8]>>,
    /// Created on the first empty indirect library. Until we gather the
    /// names, only these kept libraries need a probe for each demand.
    search: Option<Vec<DsoId>>,
    asked: usize,
}

pub(crate) fn default_version(name: &[u8]) -> bool {
    name.windows(2).any(|pair| pair == b"@@")
}

impl<'link> DemandState<'link> {
    /// Keep library `index`, which answers the demands for what it defines.
    pub fn keep_library(&mut self, par: &bald_par::Par, dsos: &[SharedObject<'link>], index: usize) -> bool {
        let dso = &dsos[index];
        let id = DsoId::from_usize_unchecked(index);
        let new = self.used_dsos.insert(id);
        if new {
            // An indirect library can keep its imports and dependencies
            // even when filtering for weak definitions left it no exports.
            if let Some(names) = &mut self.provided.names {
                names.extend(dso.defs.keys());
            } else if dso.indirect && dso.defs.is_empty() {
                self.provided.search.get_or_insert_with(|| self.kept.clone());
            } else if let Some(search) = &mut self.provided.search {
                search.push(id);
            }
            self.kept.push(id);
        }
        let unresolved = &self.unresolved;
        let answers = |name: &[u8], symbol: &DsoSym<'_>| {
            unresolved.get(name).is_some_and(|demand| !demand.common || dso.displaces_common(symbol))
        };
        let answered: Vec<&'link [u8]> = if dso.defs.len() < unresolved.len() {
            let hit = |(&name, &symbol): (&&'link [u8], &&DsoSym<'_>)| answers(name, symbol).then_some(name);
            let mut found: Vec<_> = if dso.defs.len() >= 4096 {
                dso.defs.par_iter(par).filter_map(hit).collect()
            } else {
                dso.defs.iter(par).filter_map(hit).collect()
            };
            // The library's own names miss a demand for a default version.
            let versioned = self
                .default_versions
                .get_or_insert_with(|| unresolved.keys().copied().filter(|name| default_version(name)).collect());
            found.extend(versioned.iter().filter(|name| dso.definition(name).is_some_and(|s| answers(name, s))));
            found
        } else {
            let hit = |&name: &&'link [u8]| dso.definition(name).is_some_and(|symbol| answers(name, symbol));
            if unresolved.len() >= 1024 {
                par.iter(unresolved).map(|(name, _)| name).filter(|name| hit(name)).copied().collect()
            } else {
                unresolved.keys().filter(|name| hit(name)).copied().collect()
            }
        };
        for name in answered {
            if self.unresolved.remove(name).is_some_and(|demand| demand.common) {
                self.replaced_commons.insert(name);
            }
        }
        new
    }

    /// Announce about `count` calls of [`Self::is_provided`].
    pub fn expect_asks(&mut self, dsos: &[SharedObject<'link>], count: usize) {
        if self.provided.names.is_some() {
            return;
        }
        self.provided.asked = self.provided.asked.saturating_add(count.saturating_mul(self.used_dsos.len()));
        if self.provided.asked < 1 << 21 {
            return;
        }
        // Gathering a name costs about as much as asking eight libraries.
        let used = || self.used_dsos.iter().map(|id| &dsos[id.index()].defs);
        if used().map(|defs| defs.len()).sum::<usize>().saturating_mul(8) < self.provided.asked {
            self.provided.names = Some(used().flat_map(|defs| defs.keys().copied()).collect());
        }
    }

    /// Whether a kept library defines `name`.
    pub fn is_provided(&self, dsos: &[SharedObject], name: &[u8]) -> bool {
        self.provided.names.as_ref().map_or_else(
            || {
                let defines = Definitions::provides(name);
                let hit = |id: &DsoId| defines(&dsos[id.index()].defs);
                match &self.provided.search {
                    Some(search) => search.iter().any(hit),
                    None => self.used_dsos.iter().any(hit),
                }
            },
            |names| names.contains(name),
        )
    }
}
