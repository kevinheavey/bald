//! The names an --as-needed demand query asks about, and the matches of
//! the link's inputs against them.
use bald_dynamic::{DsoRef, DsoRefKind, SharedObject};
use bald_input_name::NameHashKeys;
use bald_par::Par;
use bald_resolve_demand_preparation as preparation;
use bald_resolve_demand_state::catalog::Names;
use bald_resolve_demand_state::hits::HitCache;
use bald_resolve_demand_state::{DemandSlot, FirstSeen, PluginRescan};
use bald_resolve_extract_types::demand::Kind as DemandKind;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_types::name_confirm;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The names an --as-needed query asks about: what the libraries in
/// question define, and the renames of wrapped references to them.
#[derive(Clone)]
pub struct Interest {
    pub names: Arc<Names>,
    pub renames: FxHashMap<(u64, usize), (u64, usize)>,
    /// Each input's matches against these names and renames.
    pub hits: Arc<HitCache<(usize, DemandKind)>>,
}
impl Interest {
    /// The names `dsos` define, and each one's slots, in definition order.
    pub fn new(
        par: &bald_par::Par,
        keys: &NameHashKeys,
        dsos: &[&SharedObject<'_>],
        weak: bool,
    ) -> (Self, Vec<Vec<usize>>) {
        let total: usize = dsos.iter().map(|dso| dso.defs.len()).sum();
        let largest = dsos.iter().map(|dso| dso.defs.len()).max().unwrap_or(0);
        let parallel = preparation::selected(total, largest);
        let mut names = Names::new(total, largest, weak);
        let by_library = if parallel {
            preparation::hashes(par, keys, dsos)
                .into_iter()
                .map(|hashes| hashes.into_iter().map(|(hash, len)| names.insert(hash, len)).collect())
                .collect()
        } else {
            dsos.iter()
                .map(|dso| match dso.defs.confirms(par, keys) {
                    Some(confirms) => dso
                        .defs
                        .keys()
                        .zip(confirms)
                        .map(|(name, &confirm)| names.insert(confirm, name.len()))
                        .collect(),
                    None => dso.defs.keys().map(|name| names.insert(name_confirm(keys, name), name.len())).collect(),
                })
                .collect()
        };
        (Self { names: Arc::new(names), renames: FxHashMap::default(), hits: Arc::default() }, by_library)
    }
    /// The matches of each of the first `limit` inputs, live and not yet
    /// `scanned`, against these names; cached per input.
    pub fn hits<'link, T: ExtractionInput<'link>>(
        &self,
        par: &Par,
        keys: &NameHashKeys,
        (files, live): (&[T], &[bool]),
        plugin_rescan: Option<&PluginRescan>,
        limit: usize,
        scanned: &[bool],
    ) -> Vec<Vec<(usize, DemandKind)>> {
        par.iter(&files[..limit])
            .zip(&live[..limit])
            .zip(scanned)
            .enumerate()
            .map(|(index, ((file, &live), &scanned))| {
                if !live || scanned {
                    return Vec::new();
                }
                let plugin =
                    file.is_plugin_input() || plugin_rescan.is_some_and(|policy| policy.inputs.contains(&index));
                let identity = match file.extraction_view() {
                    ExtractionView::Object(object) => std::ptr::from_ref(object) as usize,
                    ExtractionView::Summary { syms, .. } => syms.as_ptr() as usize,
                    ExtractionView::Dso(_) => 0,
                };
                self.hits.get_or_scan((files.len(), index), (plugin, identity), || {
                    let names = (&*self.names, &self.renames);
                    preparation::scan_input(keys, file.extraction_view(), plugin, names)
                })
            })
            .collect()
    }
    /// Whether `reference` is a strong one to a name `dso` defines that no
    /// input before `library` was first seen defining.
    #[inline]
    pub fn leaves(
        &self,
        keys: &NameHashKeys,
        seen: &FirstSeen,
        library: usize,
        dso: &SharedObject<'_>,
        reference: &DsoRef<'_>,
    ) -> bool {
        reference.kind == DsoRefKind::Strong
            && dso.defs.contains_key(reference.name)
            && self
                .names
                .find(name_confirm(keys, reference.name), reference.name.len())
                .is_none_or(|slot| seen.definition(DemandSlot(slot)) >= library)
    }
}
