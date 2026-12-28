//! The names an --as-needed demand query asks about, and the matches of
//! the link's inputs against them.
use bald_dynamic::{DsoRef, DsoRefKind, SharedObject};
use bald_input_name::NameHashKeys;
use bald_input_types::GsymMeta;
use bald_par::Par;
use bald_resolve_demand_preparation as preparation;
use bald_resolve_demand_state::catalog::Names;
use bald_resolve_demand_state::hits::HitCache;
use bald_resolve_demand_state::{FirstSeen, PluginRescan};
use bald_resolve_extract_types::demand::{DemandSlot, Hit};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::LazyTable;
use bald_resolve_types::name_confirm;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::sync::Arc;

pub mod groups;

/// A group and its caller start with the same empty history. Either may
/// take a private copy before its first read, and some callers never read
/// the empty history at all. Delay the four dense columns until first use.
#[derive(Clone)]
pub struct History {
    slots: usize,
    events: bald_par::Once<FirstSeen>,
}

impl History {
    pub fn new(slots: usize) -> Self {
        Self { slots, events: bald_par::Once::new() }
    }
}

impl std::ops::Deref for History {
    type Target = FirstSeen;
    fn deref(&self) -> &FirstSeen {
        self.events.get_or_init(|| FirstSeen::new(self.slots))
    }
}
impl std::ops::DerefMut for History {
    fn deref_mut(&mut self) -> &mut FirstSeen {
        if self.events.get().is_none() {
            self.events = FirstSeen::new(self.slots).into();
        }
        self.events.get_mut().unwrap()
    }
}

/// The names an --as-needed query asks about: what the libraries in
/// question define, and the renames of wrapped references to them.
#[derive(Clone)]
pub struct Interest {
    pub names: Arc<Names>,
    pub renames: FxHashMap<(u64, usize), (u64, usize)>,
    /// Each input's matches against these names and renames.
    pub hits: Arc<HitCache<Hit>>,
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
    #[inline]
    pub fn slot(&self, keys: &NameHashKeys, name: &[u8]) -> Option<DemandSlot> {
        self.names.find(name_confirm(keys, name), name.len())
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
    ) -> Vec<Vec<Hit>> {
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
    /// input before position `from` was first seen defining.
    #[inline]
    pub fn leaves(
        &self,
        keys: &NameHashKeys,
        seen: &FirstSeen,
        from: usize,
        dso: &SharedObject<'_>,
        reference: &DsoRef<'_>,
    ) -> bool {
        reference.kind == DsoRefKind::Strong
            && dso.defs.contains_key(reference.name)
            && self.slot(keys, reference.name).is_none_or(|slot| seen.definition(slot) >= from)
    }
}

/// The --as-needed libraries whose retention can matter to archive
/// selection, in input order, and whether any input came from a plugin.
pub fn candidates<'a, 'link: 'a, T: ExtractionInput<'link>>(
    name_hash_keys: &NameHashKeys,
    files: &'a [T],
    lazy: &LazyTable,
    plugin_libraries: bool,
    (values, requested): (&[bald_resolve_extract_types::expressions::Provide], &[bald_script_name::Name]),
) -> (Vec<usize>, Vec<&'a SharedObject<'link>>, bool) {
    let names = bald_resolve_extract_types::demand::script_names(values);
    let mut libraries = Vec::new();
    let mut dsos = Vec::new();
    let mut candidates = Vec::new();
    let mut track_weak = plugin_libraries;
    let mut common = false;
    for (index, file) in files.iter().enumerate() {
        if !common
            && file.is_plugin_input()
            && matches!(file.extraction_view(), ExtractionView::Summary { meta, .. }
                if meta.first().is_some_and(|row| row.flags & GsymMeta::PLUGIN_HAS_COMMON != 0))
        {
            common = true;
            libraries.clear();
            dsos.clear();
            candidates.clear();
            for (prior, file) in files[..index].iter().enumerate() {
                if let ExtractionView::Dso(dso) = file.extraction_view()
                    && dso.as_needed
                {
                    libraries.push(prior);
                    dsos.push(dso);
                    candidates.push((prior, dso, true));
                }
            }
        }
        if !track_weak {
            track_weak = file.is_plugin_input();
        }
        let ExtractionView::Dso(dso) = file.extraction_view() else {
            continue;
        };
        let candidate = dso.as_needed
            && (common
                || requested.iter().any(|name| dso.definition(name.as_bytes()).is_some())
                || names.iter().any(|name| dso.definition(name).is_some())
                || dso.refs.iter().any(|reference| {
                    !reference.versioned
                        && (reference.kind == DsoRefKind::Strong
                            && lazy.entry_by_name(name_hash_keys, reference.name).is_some()
                            || names.contains(reference.name))
                }));
        if names.is_empty() {
            if candidate {
                libraries.push(index);
                dsos.push(dso);
            }
        } else if dso.as_needed {
            candidates.push((index, dso, candidate));
        }
    }
    if !names.is_empty() {
        (libraries, dsos) = bald_resolve_extract_types::demand::script_predecessors(candidates);
    }
    (libraries, dsos, track_weak)
}
