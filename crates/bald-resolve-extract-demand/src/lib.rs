//! GNU --as-needed retention with cached first-read facts and DT_NEEDED-aware DSO references.
use bald_dynamic::SharedObject;
use bald_input_name::NameHashKeys;
use bald_input_types::{GsymMeta, LazySym, ObjectFile};
use bald_par::{Par, ParIteratorExt};
use bald_resolve_demand_preparation as preparation;
use bald_resolve_demand_state::candidates::{Candidates, Referrers};
use bald_resolve_demand_state::definers::{self, Settled, lookahead};
use bald_resolve_demand_state::{FirstSeen, PluginRescan};
use bald_resolve_extract_demand_interest::Interest;
use bald_resolve_extract_types::demand::{DemandSlot, Hit, every_library, group_limit, library_at, settled_shared};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::LazyTable;
use bald_resolve_types::name_confirm;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
/// Whether ascending `libraries` are needed given the inputs `live` now.
pub fn as_needed_libraries_demanded<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    name_hash_keys: &NameHashKeys,
    files: &[T],
    libraries: &[usize],
    live: &[bool],
    cache: &mut Option<DemandScan>,
) -> Vec<bool> {
    let mut demand = Demand::new(name_hash_keys, files, live, cache, true);
    demand.evaluate(par, libraries, cache);
    if let Some(scan) = cache {
        scan.kept = demand.known.iter().filter(|&(_, &kept)| kept).map(|(&library, _)| library).collect();
    }
    libraries.iter().map(|library| demand.known.get(library).copied().unwrap_or(true)).collect()
}
pub fn as_needed_libraries_demanded_at_read<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    keys: &NameHashKeys,
    files: &[T],
    library: usize,
    live: &[bool],
    cache: &mut Option<DemandScan>,
) -> bool {
    at_read_with_kept(par, keys, files, library, live, cache, &[])
}
/// Query a batch at its original first read, expanding missing catalog names once.
pub fn first_read_libraries<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    keys: &NameHashKeys,
    files: &[T],
    libraries: &[usize],
    live: &[bool],
    cache: &mut Option<DemandScan>,
) -> Vec<bool> {
    let mut demand = Demand::new(keys, files, live, cache, false);
    demand.evaluate(par, libraries, cache);
    libraries.iter().map(|library| demand.known.get(library).copied().unwrap_or(false)).collect()
}
/// Reuse prior first-read proofs in a live input set without COMMON symbols. Publish them only on explicit queries; hidden, current and future inputs are ignored.
pub fn at_read_with_kept<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    keys: &NameHashKeys,
    files: &[T],
    library: usize,
    live: &[bool],
    cache: &mut Option<DemandScan>,
    kept: &[usize],
) -> bool {
    let mut demand = Demand::new(keys, files, live, cache, false);
    demand.prior_kept = (!kept.is_empty()).then_some((library, kept));
    demand.evaluate(par, &[library], cache);
    demand.known.get(&library).copied().unwrap_or(false)
}
/// Reconsider one conditional DSO at a specific chronological group visit.
pub fn at_group_read<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    keys: &NameHashKeys,
    files: &[T],
    (library, settled): (usize, &mut Settled),
    live: &[bool],
    cache: &mut Option<DemandScan>,
) -> bool {
    let mut demand = Demand::new(keys, files, live, cache, files[library].group_event_pass() != 0);
    // `shared` holds the libraries this pass shows: it keeps every other one.
    demand.others_kept = Some(library);
    demand.settled = Some(std::mem::take(settled));
    demand.evaluate(par, &[library], cache);
    *settled = demand.settled.take().unwrap_or_default();
    demand.known(library).unwrap_or(false)
}
/// Cached --as-needed names and facts; later queries scan only new live inputs.
#[derive(Clone)]
pub struct DemandScan {
    asked: Vec<usize>,
    libraries: Arc<Vec<usize>>,
    interest: Interest,
    slots: Arc<Vec<Vec<usize>>>,
    seen: Arc<FirstSeen>,
    scanned: Vec<bool>,
    arrivals: Vec<(usize, usize)>,
    kept: Vec<usize>,
    plugin_rescan: Option<Arc<PluginRescan>>,
    /// The names of `-u`, references made before all inputs.
    requested: Arc<[bald_script_name::Name]>,
    /// The strong-referrer index, with the input count and DSOs it covers.
    referrers: Option<Arc<Referrers>>,
    /// Which libraries define each name a query has asked about.
    definers: Arc<bald_resolve_demand_state::definers::Definers>,
    /// While queries see only inputs some superset scan saw: per library,
    /// the positions of the definitions that scan found referenced or COMMON.
    focus: Option<Arc<Vec<Vec<u32>>>>,
    /// For the group queries of one selection: its inputs that are shared
    /// libraries, shown to a query or not.
    shared_inputs: Option<Arc<Vec<usize>>>,
}
pub struct DemandCatalog {
    scan: DemandScan,
}
impl DemandCatalog {
    pub fn kept(&self) -> &[usize] {
        &self.scan.kept
    }
    /// Only modeled GNU rescans need an initial retention query; symbol facts stay cached.
    pub fn initial_retention<'link, T: ExtractionInput<'link>>(
        self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        live: &[bool],
    ) -> Self {
        let libraries = self.scan.libraries.clone();
        let mut scan = Some(self.scan);
        as_needed_libraries_demanded(par, keys, files, &libraries, live, &mut scan);
        Self { scan: scan.unwrap() }
    }
    /// Reindex unchanged DSOs after removing regular inputs; reject removals or reordered libraries.
    pub fn remapped(mut self, positions: &[Option<usize>]) -> Option<Self> {
        let libraries: Option<Vec<_>> =
            self.scan.libraries.iter().map(|&i| positions.get(i).copied().flatten()).collect();
        let libraries = libraries?;
        if libraries.windows(2).any(|pair| pair[0] >= pair[1]) {
            return None;
        }
        self.scan.kept = self.scan.kept.iter().filter_map(|&i| positions.get(i).copied().flatten()).collect();
        self.scan.libraries = Arc::new(libraries);
        Some(self)
    }
    /// Begin a fresh query using the same link keys and unchanged DSO definition order.
    pub fn fresh_scan<'link, T: ExtractionInput<'link>>(self, files: &[T]) -> Option<DemandScan> {
        let scan = self.scan;
        for (&library, slots) in scan.libraries.iter().zip(scan.slots.iter()) {
            if !matches!(files.get(library).map(ExtractionInput::extraction_view),
                Some(ExtractionView::Dso(dso)) if dso.defs.len() == slots.len())
            {
                return None;
            }
        }
        let limit = group_limit(files, *scan.libraries.last()?);
        Some(DemandScan::empty(scan.interest, scan.slots, scan.libraries, limit))
    }
}
impl DemandScan {
    /// No libraries yet, but `names` that `-u` asks for.
    pub fn requesting(par: &Par, keys: &NameHashKeys, names: &[bald_script_name::Name]) -> Option<Self> {
        (!names.is_empty()).then(|| {
            let (interest, slots) = Interest::new(par, keys, &[], false);
            let scan = Self::empty(interest, Arc::new(slots), Arc::default(), 0);
            Self { requested: names.into(), ..scan }
        })
    }
    /// [`Self::requesting`] what this scan's names do.
    pub fn requests(&self, par: &Par, keys: &NameHashKeys) -> Option<Self> {
        Self::requesting(par, keys, &self.requested)
    }
    /// Configure original wrapped IR references before recording first-read facts.
    pub fn with_renames(
        par: &bald_par::Par,
        cache: &mut Option<Self>,
        keys: &NameHashKeys,
        renames: &bald_resolve_types::WrapRenames<'_>,
    ) {
        if renames.is_empty() {
            return;
        }
        let scan = cache.get_or_insert_with(|| {
            let (interest, slots) = Interest::new(par, keys, &[], true);
            Self::empty(interest, Arc::new(slots), Arc::new(Vec::new()), 0)
        });
        scan.interest.renames = renames
            .iter()
            .map(|(from, to)| ((name_confirm(keys, from), from.len()), (name_confirm(keys, to), to.len())))
            .collect();
        scan.interest.hits = Arc::default();
    }
    pub fn omit_ir_reference(&mut self, keys: &NameHashKeys, name: &[u8]) {
        if let Some(slot) = self.interest.names.find(name_confirm(keys, name), name.len()) {
            Arc::make_mut(&mut self.seen).omit_ir_reference(slot);
        }
    }
    pub fn script_events(&mut self, keys: &NameHashKeys, events: &[(&[u8], usize, bool)]) {
        self.kept.retain(|library| !events.iter().any(|&(_, at, defined)| defined && at <= *library));
        for &(name, at, defined) in events {
            if let Some(slot) = self.interest.names.find(name_confirm(keys, name), name.len()) {
                Arc::make_mut(&mut self.seen).script_event(slot, at, defined);
            }
        }
    }
    pub fn root_ir_reference(&mut self, keys: &NameHashKeys, name: &[u8], library: usize) {
        if let Some(slot) = self.interest.names.find(name_confirm(keys, name), name.len()) {
            Arc::make_mut(&mut self.seen).root_ir_reference(slot, library);
        }
    }
    pub fn retain_ir_dependencies(&mut self) -> bool {
        if self.seen.retains_ir_dependencies() || !self.seen.weak_replaced_ir() {
            return false;
        }
        Arc::make_mut(&mut self.seen).retain_ir_dependencies();
        true
    }
    pub fn replaced_ir(&self, keys: &NameHashKeys, (name, library, end): (&[u8], usize, usize)) -> bool {
        self.interest
            .names
            .find(name_confirm(keys, name), name.len())
            .is_some_and(|slot| self.seen.replaced_ir(slot, library, end))
    }
    pub fn catalog(&self) -> DemandCatalog {
        self.clone().into_catalog()
    }
    pub fn into_catalog(mut self) -> DemandCatalog {
        // Later selections have other inputs.
        self.shared_inputs = None;
        DemandCatalog { scan: self }
    }
    #[cold]
    pub fn for_group_libraries<'link, T: ExtractionInput<'link>>(
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        live: &[bool],
        cache: &mut Option<Self>,
    ) -> Box<Option<Self>> {
        let demand = Demand::new(keys, files, live, &None, false);
        let libraries: Vec<_> =
            demand.shared.iter().filter_map(|&i| demand.dso(i).filter(|d| d.as_needed).map(|dso| (i, dso))).collect();
        let scan = cache.get_or_insert_with(|| Self::new(par, &demand, Vec::new(), &[], FxHashMap::default(), None));
        let total = libraries.iter().map(|(_, dso)| dso.defs.len()).sum::<usize>();
        let largest = libraries.iter().map(|(_, dso)| dso.defs.len()).max().unwrap_or(0);
        scan.interest.hits = Arc::default();
        let names = Arc::make_mut(&mut scan.interest.names);
        names.track_weak |= demand.track_weak;
        names.resize_for(total, largest);
        let mut old = Arc::unwrap_or_clone(std::mem::take(&mut scan.libraries)).into_iter().peekable();
        let mut old_slots = Arc::unwrap_or_clone(std::mem::take(&mut scan.slots)).into_iter();
        scan.libraries = Arc::new(libraries.iter().map(|&(library, _)| library).collect());
        // Hash and enter new libraries' names in parallel.
        let reused: Vec<bool> = libraries.iter().map(|&(library, _)| old.next_if_eq(&library).is_some()).collect();
        let fresh: Vec<_> = libraries.iter().zip(&reused).filter(|pair| !*pair.1).map(|(pair, _)| pair.1).collect();
        let mut entered = names.insert_all(par, &preparation::hashes(par, keys, &fresh)).into_iter();
        scan.slots = Arc::new(
            reused
                .iter()
                .map(|&reused| match reused {
                    true => old_slots.next().unwrap(),
                    false => entered.next().unwrap(),
                })
                .collect(),
        );
        debug_assert!(old.next().is_none());
        let count = names.slot_count();
        scan.seen = Arc::new(FirstSeen::new(count));
        scan.scanned.resize(group_limit(files, *scan.libraries.last().unwrap_or(&0)), false);
        let mut group = scan.restarted_with(scan.seen.clone());
        group.asked.clone_from(&group.libraries);
        group.plugin_rescan = None;
        // `track_weak` already covers every input.
        group.shared_inputs = Some(Arc::new(every_library(files).into_iter().map(|(index, _)| index).collect()));
        Box::new(Some(group))
    }
    /// Until [`Self::unfocus`], queries see only some of `live`: see
    /// [`bald_resolve_demand_state::focus`]. Per input: whether it is a
    /// library no such query can keep.
    pub fn focus_on<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        live: &[bool],
    ) -> Vec<bool> {
        self.focus = None;
        let mut never = vec![false; files.len()];
        let plain = self.plugin_rescan.is_none() && self.interest.renames.is_empty();
        let Some(referrers) = self.referrers.clone().filter(|index| plain && index.files == files.len()) else {
            return never;
        };
        let mut probe = Some(self.clone());
        let demand = Demand::new(keys, files, live, &probe, false);
        let Some(probe) = probe.as_mut() else { return never };
        probe.prepare_group_query(live);
        probe.update(par, &demand);
        if !probe.seen.plugin_references().is_empty() {
            return never;
        }
        let names = &self.interest.names;
        let slot = |name: &[u8]| names.find(name_confirm(keys, name), name.len()).map(|slot| slot.0);
        let mut shared = referrers.referenced_slots(names.slot_count(), slot);
        for requested in self.requested.iter().filter_map(|name| slot(name.as_bytes())) {
            shared[requested] = true;
        }
        let (never_at, focus) = bald_resolve_demand_state::focus(par, &probe.seen, &self.slots, &shared);
        for (&library, never_at) in self.libraries.iter().zip(never_at) {
            never[library] = never_at;
        }
        self.focus = Some(Arc::new(focus));
        never
    }
    /// Before asking about many libraries at their first reads with one
    /// `live` set: record its inputs' facts, and find in parallel what each
    /// question needs of its library. [`Self::unfocus`] ends it.
    pub fn prepare_first_reads<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        live: &[bool],
    ) {
        if self.plugin_rescan.is_some() || !self.interest.renames.is_empty() {
            return;
        }
        let probe = Some(self.clone());
        let demand = Demand::new(keys, files, live, &probe, false);
        drop(probe);
        self.update(par, &demand);
        if !self.seen.plugin_references().is_empty() {
            return;
        }
        let libraries = every_library(files);
        if libraries.iter().any(|(_, dso)| dso.defs.is_edited()) {
            return;
        }
        let referrers = self.referrers.get_or_insert_with(|| Arc::new(Referrers::index(files, &[])));
        let asked: Vec<_> =
            libraries.iter().copied().filter(|(index, _)| self.libraries.binary_search(index).is_ok()).collect();
        referrers.prepare(par, &asked);
        let (_, focus) = bald_resolve_demand_state::focus(
            par,
            &self.seen,
            &self.slots,
            &vec![false; self.interest.names.slot_count()],
        );
        self.focus = Some(Arc::new(focus));
    }
    /// Reuse `other`'s index of the same inputs' shared libraries.
    pub fn share_referrers(&mut self, other: &Self) {
        self.referrers.clone_from(&other.referrers);
    }
    pub fn unfocus(&mut self) {
        self.focus = None;
    }
    pub fn prepare_group_query(&mut self, live: &[bool]) {
        self.kept.clear();
        // Every query asks this of every input: compare a run at a time.
        let limit = self.scanned.len().min(live.len());
        let lost = (self.scanned[..limit].chunks(64).zip(live[..limit].chunks(64))).any(|(scanned, live)| {
            scanned.iter().zip(live).fold(false, |lost, (&scanned, &live)| lost | (scanned & !live))
        });
        if !lost {
            return;
        }
        Arc::make_mut(&mut self.seen).forget_inputs();
        self.scanned.fill(false);
    }
    pub fn after_loads(&self, loads: &[(usize, usize)]) -> Self {
        let mut scan = self.restarted();
        scan.interest.renames = self.interest.renames.clone();
        scan.arrivals = loads.to_vec();
        scan.arrivals.sort_unstable_by_key(|load| load.0);
        scan
    }
    pub fn plugin_rescan(
        &mut self,
        keys: &NameHashKeys,
        inputs: std::ops::Range<usize>,
        references: &[String],
        boundary: usize,
    ) {
        self.scanned.resize(boundary, false);
        let names = references
            .iter()
            .map(|name| {
                let raw = (name_confirm(keys, name.as_bytes()), name.len());
                self.interest.renames.get(&raw).copied().unwrap_or(raw)
            })
            .collect();
        let mut policy = PluginRescan { inputs, boundary, names, original: FxHashSet::default() };
        policy.bind(&self.interest.names);
        self.plugin_rescan = Some(Arc::new(policy));
    }
    fn new<'a, 'link: 'a, T: ExtractionInput<'link>>(
        par: &Par,
        demand: &Demand<'a, T>,
        libraries: Vec<usize>,
        dsos: &[&SharedObject<'link>],
        renames: FxHashMap<(u64, usize), (u64, usize)>,
        plugin_rescan: Option<Arc<PluginRescan>>,
    ) -> Self {
        let (mut interest, slots) = Interest::new(par, demand.name_hash_keys, dsos, demand.track_weak);
        interest.renames = renames;
        let limit = group_limit(demand.files, libraries.last().copied().unwrap_or(0))
            .max(plugin_rescan.as_ref().map_or(0, |policy| policy.boundary));
        let mut scan = Self::empty(interest, Arc::new(slots), Arc::new(libraries), limit);
        scan.plugin_rescan = plugin_rescan;
        if let Some(policy) = &mut scan.plugin_rescan {
            Arc::make_mut(policy).bind(&scan.interest.names);
        }
        scan.update(par, demand);
        scan
    }
    fn empty(interest: Interest, slots: Arc<Vec<Vec<usize>>>, libraries: Arc<Vec<usize>>, limit: usize) -> Self {
        Self {
            asked: libraries.as_ref().clone(),
            libraries,
            seen: Arc::new(FirstSeen::new(interest.names.slot_count())),
            interest,
            slots,
            scanned: vec![false; limit],
            arrivals: Vec::new(),
            kept: Vec::new(),
            plugin_rescan: None,
            requested: Arc::default(),
            referrers: None,
            definers: Arc::default(),
            focus: None,
            shared_inputs: None,
        }
    }
    fn update<'a, 'link: 'a, T: ExtractionInput<'link>>(&mut self, par: &Par, demand: &Demand<'a, T>) {
        let limit = self.scanned.len();
        if limit <= demand.files.len() && self.scanned == demand.live[..limit] {
            return;
        }
        let hits = self.interest.hits(
            par,
            demand.name_hash_keys,
            (demand.files, demand.live),
            demand.plugin_rescan.as_deref(),
            limit,
            &self.scanned,
        );
        self.merge(hits.into_iter());
        self.scanned.copy_from_slice(&demand.live[..limit]);
    }
    pub fn restarted(&self) -> Self {
        self.restarted_with(Arc::new(FirstSeen::new(self.interest.names.slot_count())))
    }
    fn restarted_with(&self, seen: Arc<FirstSeen>) -> Self {
        Self {
            asked: self.asked.clone(),
            libraries: self.libraries.clone(),
            interest: self.interest.clone(),
            slots: self.slots.clone(),
            seen,
            scanned: vec![false; self.scanned.len()],
            arrivals: self.arrivals.clone(),
            kept: Vec::new(),
            plugin_rescan: self.plugin_rescan.clone(),
            requested: self.requested.clone(),
            referrers: self.referrers.clone(),
            definers: self.definers.clone(),
            focus: self.focus.clone(),
            shared_inputs: self.shared_inputs.clone(),
        }
    }
    pub fn for_candidates<'link, T: ExtractionInput<'link>>(
        par: &bald_par::Par,
        name_hash_keys: &NameHashKeys,
        files: &[T],
        lazy: &LazyTable,
        renames: &bald_resolve_types::WrapRenames<'_>,
        plugin_libraries: bool,
        (values, requested): (&[bald_resolve_extract_types::expressions::Provide], &[bald_script_name::Name]),
    ) -> Option<Self> {
        if lazy.order().is_lld() {
            return None;
        }
        let (libraries, dsos, track_weak) = bald_resolve_extract_demand_interest::candidates(
            name_hash_keys,
            files,
            lazy,
            plugin_libraries,
            (values, requested),
        );
        let limit = match libraries.last() {
            Some(&last) => group_limit(files, last),
            None if plugin_libraries => 0,
            None => return None,
        };
        let (mut interest, slots) = Interest::new(par, name_hash_keys, &dsos, track_weak);
        interest.renames = renames
            .iter()
            .map(|(from, to)| {
                ((name_confirm(name_hash_keys, from), from.len()), (name_confirm(name_hash_keys, to), to.len()))
            })
            .collect();
        let mut scan = Self::empty(interest, Arc::new(slots), Arc::new(libraries), limit);
        scan.requested = requested.into();
        Some(scan)
    }
    pub fn note_object(&self, name_hash_keys: &NameHashKeys, object: &ObjectFile<'_>, hits: &mut Vec<Hit>) {
        preparation::object::scan_object(name_hash_keys, object, (&self.interest.names, &self.interest.renames), hits);
    }
    pub fn note_summary<const PLUGIN: bool>(
        &self,
        name_hash_keys: &NameHashKeys,
        syms: &[LazySym<'_>],
        meta: &[GsymMeta],
        hits: &mut Vec<Hit>,
    ) {
        preparation::summary::scan::<PLUGIN>(
            name_hash_keys,
            syms,
            meta,
            &self.interest.names,
            &self.interest.renames,
            hits,
        );
    }
    pub fn absorb(&mut self, hits: impl Iterator<Item = Vec<Hit>>, live: &[bool], rescan: bool) {
        self.merge(hits);
        let limit = self.scanned.len();
        if rescan {
            self.scanned.fill(false);
        } else {
            self.scanned.copy_from_slice(&live[..limit]);
        }
    }
    fn merge(&mut self, hits: impl Iterator<Item = Vec<Hit>>) {
        if self.plugin_rescan.is_some() || !self.arrivals.is_empty() {
            self.merge_impl::<true>(hits);
        } else {
            self.merge_impl::<false>(hits);
        }
    }
    fn merge_impl<const LATE: bool>(&mut self, hits: impl Iterator<Item = Vec<Hit>>) {
        let mut files = hits.enumerate().filter(|(_, hits)| !hits.is_empty());
        // Empty scans must not clone a shared history.
        let Some(first) = files.next() else { return };
        Arc::make_mut(&mut self.seen).record_batch(|batch| {
            let mut next = Some(first);
            while let Some((file, hits)) = next {
                let policy = self.plugin_rescan.as_deref().filter(|policy| LATE && policy.inputs.contains(&file));
                let arrival = if LATE {
                    self.arrivals
                        .binary_search_by_key(&file, |load| load.0)
                        .map_or(file, |index| self.arrivals[index].1)
                } else {
                    file
                };
                batch.file(arrival, policy, hits);
                next = files.next();
            }
        });
    }
    fn position(&self, library: usize) -> Option<usize> {
        self.libraries.binary_search(&library).ok()
    }
}
struct Demand<'a, T> {
    name_hash_keys: &'a NameHashKeys,
    files: &'a [T],
    live: &'a [bool],
    plugin_rescan: Option<Arc<PluginRescan>>,
    known: FxHashMap<usize, bool>,
    /// Every shown library but this one is kept.
    others_kept: Option<usize>,
    settled: Option<Settled>,
    prior_kept: Option<(usize, &'a [usize])>,
    shared: Vec<usize>,
    track_weak: bool,
    group_definitions: FxHashMap<usize, FxHashSet<&'a [u8]>>,
    rescan_groups: bool,
    /// The first shown library with edited definitions.
    first_edited: Option<usize>,
    /// Every library, shown or not, and the ends of the groups asked about:
    /// finding either passes over the inputs, archive members included.
    libraries: std::cell::OnceCell<Vec<usize>>,
    group_limits: std::cell::RefCell<Vec<std::ops::Range<usize>>>,
}
impl<'a, 'link: 'a, T: ExtractionInput<'link>> Demand<'a, T> {
    fn new(keys: &'a NameHashKeys, files: &'a [T], live: &'a [bool], cache: &Option<DemandScan>, rescan: bool) -> Self {
        let tracked = cache.as_ref().is_some_and(|scan| scan.interest.names.track_weak);
        let (shared, track_weak) = match cache.as_ref().and_then(|scan| scan.shared_inputs.as_ref()) {
            Some(inputs) => {
                let shown = |&index: &usize| matches!(files[index].extraction_view(), ExtractionView::Dso(_));
                (inputs.iter().copied().filter(shown).collect(), tracked)
            }
            None => bald_resolve_extract_types::demand::shared_inputs(files, tracked),
        };
        Self {
            name_hash_keys: keys,
            files,
            live,
            rescan_groups: rescan,
            plugin_rescan: cache.as_ref().and_then(|scan| scan.plugin_rescan.clone()),
            known: if rescan {
                cache.as_ref().map(|s| s.kept.iter().map(|&i| (i, true)).collect()).unwrap_or_default()
            } else {
                FxHashMap::default()
            },
            others_kept: None,
            settled: None,
            prior_kept: None,
            shared,
            track_weak,
            group_definitions: FxHashMap::default(),
            first_edited: None,
            libraries: std::cell::OnceCell::new(),
            group_limits: std::cell::RefCell::default(),
        }
    }
}
impl<'a, 'link: 'a, T: ExtractionInput<'link>> Demand<'a, T> {
    fn known(&self, library: usize) -> Option<bool> {
        match self.others_kept {
            Some(asked) if asked != library => Some(true),
            _ => self.known.get(&library).copied(),
        }
    }
    /// [`every_library`]'s inputs.
    fn libraries(&self) -> &[usize] {
        self.libraries.get_or_init(|| every_library(self.files).into_iter().map(|(index, _)| index).collect())
    }
    /// [`group_limit`], which is one for a whole group.
    fn group_limit(&self, library: usize) -> usize {
        if !self.dso(library).is_some_and(|dso| dso.grouped) {
            return library;
        }
        let mut limits = self.group_limits.borrow_mut();
        if let Some(run) = limits.iter().find(|run| run.contains(&library)) {
            return run.end;
        }
        let end = group_limit(self.files, library);
        limits.push(library..end);
        end
    }
    fn boundary(&self, library: usize) -> usize {
        let original = if self.rescan_groups { self.group_limit(library) } else { library };
        self.plugin_rescan
            .as_ref()
            .filter(|p| self.rescan_groups && !p.inputs.is_empty() && library >= p.inputs.start)
            .map_or(original, |p| original.max(p.boundary + 1))
    }
    fn dso(&self, index: usize) -> Option<&'a SharedObject<'link>> {
        match self.files[index].extraction_view() {
            ExtractionView::Dso(dso) => Some(dso),
            ExtractionView::Object(_) | ExtractionView::Summary { .. } => None,
        }
    }
    fn kept(&self, index: usize, dso: &SharedObject<'_>) -> bool {
        !dso.as_needed || self.known(index).unwrap_or(false)
    }
    fn evaluate(&mut self, par: &Par, libraries: &[usize], cache: &mut Option<DemandScan>) {
        let mut asked = Vec::new();
        let mut dsos = Vec::new();
        for &library in libraries {
            if self.known(library).is_some() {
                continue;
            }
            if self.prior_kept.is_some_and(|(boundary, kept)| library < boundary && kept.contains(&library))
                && self.dso(library).is_some_and(|dso| dso.as_needed)
            {
                self.known.insert(library, true);
                continue;
            }
            match self.dso(library) {
                Some(dso) => {
                    asked.push(library);
                    dsos.push(dso);
                }
                None => {
                    self.known.insert(library, true);
                }
            }
        }
        if asked.is_empty() {
            return;
        }
        // Queries share one index of every DSO seen so far; each filters it by
        // the DSOs it sees. It grows only when a query sees a new one.
        let previous =
            (cache.as_ref().and_then(|scan| scan.referrers.clone())).filter(|index| index.files == self.files.len());
        let referrers = match previous {
            Some(index) if self.shared.iter().all(|dso| index.indexed.binary_search(dso).is_ok()) => index,
            _ => Arc::new(Referrers::index(self.files, &self.shared)),
        };
        match cache {
            Some(scan) if asked.iter().all(|library| scan.asked.binary_search(library).is_ok()) => {
                scan.update(par, self);
            }
            Some(scan) if asked.iter().all(|library| scan.position(*library).is_some()) => {
                (scan.asked, scan.kept) = (asked.clone(), Vec::new());
                scan.update(par, self);
            }
            _ => {
                let renames = cache.as_ref().map(|scan| scan.interest.renames.clone()).unwrap_or_default();
                let mut tracked = cache.as_ref().map(|scan| scan.libraries.as_ref().clone()).unwrap_or_default();
                tracked.extend_from_slice(&asked);
                tracked.sort_unstable();
                tracked.dedup();
                let tracked_dsos: Vec<_> = tracked.iter().filter_map(|&library| self.dso(library)).collect();
                let plugin_rescan =
                    cache.as_ref().and_then(|scan| scan.plugin_rescan.clone()).or_else(|| self.plugin_rescan.clone());
                let mut scan = if tracked_dsos.len() == tracked.len() {
                    DemandScan::new(par, self, tracked, &tracked_dsos, renames, plugin_rescan)
                } else {
                    DemandScan::new(par, self, asked.clone(), &dsos, renames, plugin_rescan)
                };
                scan.asked = asked.clone();
                scan.requested = cache.as_ref().map(|scan| scan.requested.clone()).unwrap_or_default();
                *cache = Some(scan);
            }
        }
        if let Some(scan) = cache.as_mut() {
            scan.referrers = Some(referrers.clone());
        }
        let Some(scan) = cache.as_ref() else {
            return;
        };
        for &library in &asked {
            self.known.insert(library, false);
        }
        let boundaries: Vec<usize> = asked.iter().map(|&library| self.boundary(library)).collect();
        let keys = self.name_hash_keys;
        let plugin_policy = self.plugin_rescan.as_deref();
        let files = self.files;
        let candidates: Vec<Option<Candidates<'link>>> = {
            let of = |par: &Par, ((&library, dso), &boundary): ((&usize, &&'a SharedObject<'link>), &usize)| {
                let position = scan.position(library)?;
                let slots = &scan.slots[position];
                let focus = scan.focus.as_ref().map(|focus| &focus[position][..]);
                let original = if plugin_policy.is_some() { group_limit(files, library) } else { boundary };
                // Only DSOs replayed after the first claimed IR can see later
                // DSO demand. Regular and COMMON facts keep original order.
                let referrers_until = plugin_policy
                    .filter(|policy| library >= policy.inputs.start)
                    .map_or(original, |policy| original.max(policy.boundary));
                Some(Candidates::of(
                    par,
                    &scan.seen,
                    (&referrers, &self.shared),
                    |name| scan.interest.names.find(name_confirm(keys, name), name.len()).map(|slot| slot.0),
                    (library, boundary, referrers_until, original),
                    dso,
                    (slots, focus),
                ))
            };
            if asked.len() == 1 {
                // Not worth waking the pool.
                vec![of(par, ((&asked[0], &dsos[0]), &boundaries[0]))]
            } else {
                (par.iter(&asked).zip(&dsos).zip(&boundaries)).map_par(of).collect()
            }
        };
        if asked.len() > 1 {
            let first: Vec<&[u8]> = (candidates.iter().flatten())
                .flat_map(|candidates| candidates.guarded.iter().take(8).map(|&(name, ..)| name))
                .collect();
            self.prepare_definers(par, scan, &first);
        }
        loop {
            let mut changed = false;
            for ((&library, dso), candidates) in asked.iter().zip(&dsos).zip(&candidates) {
                if self.known(library) == Some(true) {
                    continue;
                }
                let Some(candidates) = candidates else {
                    continue;
                };
                let demanded = self.demanded(par, scan, library, dso, candidates);
                if demanded {
                    self.known.insert(library, true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    fn prepare_definers(&self, par: &Par, scan: &DemandScan, names: &[&[u8]]) {
        let inputs = scan.shared_inputs.as_deref().map_or_else(|| self.libraries(), Vec::as_slice);
        let libraries: Vec<_> = inputs.iter().filter_map(|&index| library_at(self.files, index)).collect();
        if libraries.iter().any(|(_, dso)| dso.defs.is_edited()) {
            return;
        }
        scan.definers.prepare(par, names, self.files.len(), &libraries);
    }
    fn shared_before(&self, library: usize) -> impl Iterator<Item = (usize, &'a SharedObject<'link>)> {
        bald_resolve_extract_types::demand::preceding_shared(self.files, &self.shared, library)
    }
    fn shared_definition_before(&mut self, par: &Par, scan: &DemandScan, library: usize, name: &[u8]) -> bool {
        let mut unasked = Vec::new();
        let hash = bald_dso_definitions::name_hash(name);
        let libraries = || self.libraries().iter().filter_map(|&index| Some((index, self.dso(index)?)));
        let definers = scan.definers.of((name, hash), self.files.len(), |index| self.dso(index), libraries);
        let edited = match self.first_edited {
            Some(edited) => edited,
            None => {
                let edited = (self.shared.iter().copied())
                    .find(|&at| self.dso(at).is_some_and(|dso| dso.defs.is_edited()))
                    .unwrap_or(usize::MAX);
                self.first_edited = Some(edited);
                edited
            }
        };
        // Unedited libraries are the recorded ones, at any pass.
        let first_read = self.files[library].group_event_pass() == 0;
        let vouched = if first_read { library } else { self.files.len() };
        let preceding = if definers.0 >= vouched && edited >= vouched {
            let precedes = bald_resolve_extract_types::demand::precedes(self.files, library);
            definers::vouched(&definers, |at| precedes(at).then(|| self.dso(at)).flatten(), name, hash)
        } else {
            (self.shared_before(library))
                .filter(|&(index, dso)| definers::defines(&definers, index, dso, name, hash))
                .collect()
        };
        for (index, dso) in preceding {
            if self.known(index) == Some(false) {
                continue;
            }
            if self.kept(index, dso) {
                return true;
            }
            unasked.push(index);
        }
        self.evaluate_cached(par, &unasked, scan);
        unasked.into_iter().any(|index| self.known(index) == Some(true))
    }
    /// [`Self::shared_definition_before`], remembering in [`Self::settled`]
    /// what answers for later visits too.
    fn settled_before(
        &mut self,
        par: &Par,
        scan: &DemandScan,
        (library, slot): (usize, DemandSlot),
        name: &[u8],
    ) -> bool {
        if self.settled.as_ref().is_some_and(|settled| settled.contains(&(library, slot.0))) {
            return true;
        }
        let defined = self.shared_definition_before(par, scan, library, name);
        if defined && let Some(settled) = &mut self.settled {
            settled.insert((library, slot.0));
        }
        defined
    }
    fn demanded(
        &mut self,
        par: &Par,
        scan: &DemandScan,
        library: usize,
        dso: &SharedObject<'link>,
        candidates: &Candidates<'link>,
    ) -> bool {
        let seen = &scan.seen;
        let boundary = self.boundary(library);
        let common_boundary = if self.plugin_rescan.is_some() { self.group_limit(library) } else { boundary };
        let regular = candidates.guarded.iter().enumerate().any(|(at, &(name, symbol, slot))| {
            let ahead = lookahead(at).min(candidates.guarded.len() - at);
            if ahead > 16 {
                let settled =
                    |slot: usize| self.settled.as_ref().is_some_and(|settled| settled.contains(&(library, slot)));
                let names: Vec<&[u8]> = (candidates.guarded[at..at + ahead].iter())
                    .filter(|&&(.., slot)| !settled(slot))
                    .map(|&(name, ..)| name)
                    .collect();
                self.prepare_definers(par, scan, &names);
            }
            let slot = DemandSlot(slot);
            let first_reference = seen.reference_at(slot, name, symbol, library, boundary);
            let reference = first_reference < boundary
                && seen.definition(slot) >= library
                && (first_reference < library
                    || seen.definition(slot) >= boundary
                    || !self.settled_at_group_end(boundary, name))
                && !self.settled_before(par, scan, (library, slot), name);
            let common = seen.common(slot) < common_boundary
                && dso.displaces_common(symbol)
                && seen.strong_definition(slot) >= if seen.common(slot) < library { library } else { common_boundary }
                && !self.shared_before(library).any(|(index, earlier)| {
                    self.kept(index, earlier)
                        && earlier.definition(name).is_some_and(|symbol| earlier.displaces_common(symbol))
                });
            reference || common
        });
        regular
            || scan.requested.iter().any(|name| self.requested(par, scan, (library, dso), name.as_bytes()))
            || self.demanded_by_shared(par, scan, library, dso, &candidates.referrers)
    }
    /// Whether `library` is the first input to define `name`, which `-u` asks
    /// for. With IR inputs GNU ld takes a later member's definition instead.
    fn requested(
        &mut self,
        par: &Par,
        scan: &DemandScan,
        (library, dso): (usize, &SharedObject<'link>),
        name: &[u8],
    ) -> bool {
        let slot = scan.interest.names.find(name_confirm(self.name_hash_keys, name), name.len());
        (dso.archive_mode.is_some() || !self.track_weak)
            && dso.definition(name).is_some()
            && slot.is_some_and(|slot| {
                scan.seen.definition(slot) >= library && !self.settled_before(par, scan, (library, slot), name)
            })
    }
    #[cold]
    fn settled_at_group_end(&mut self, boundary: usize, name: &[u8]) -> bool {
        let files = self.files;
        let source = self.live;
        let rescan = self.plugin_rescan.as_ref().is_some_and(|p| !p.inputs.is_empty() && boundary > p.boundary);
        self.group_definitions
            .entry(boundary)
            .or_insert_with(|| {
                bald_resolve_demand_state::definitions::group_definitions(files, source, boundary, rescan)
            })
            .contains(name)
    }
    fn demanded_by_shared(
        &mut self,
        par: &Par,
        scan: &DemandScan,
        library: usize,
        dso: &SharedObject<'link>,
        candidates: &[usize],
    ) -> bool {
        let soname = dso.soname.as_slice();
        let boundary = self.boundary(library);
        let referrers: Vec<(usize, &'a SharedObject<'link>)> = (candidates.iter().copied())
            .filter_map(|other| self.dso(other).map(|dso| (other, dso)))
            .filter(|(_, other)| !other.needed.contains(&soname))
            .collect();
        let unasked: Vec<usize> = referrers
            .iter()
            .filter(|(index, other)| other.as_needed && self.known(*index).is_none())
            .map(|&(index, _)| index)
            .collect();
        self.evaluate_cached(par, &unasked, scan);
        let demanded = referrers.into_iter().any(|(index, other)| {
            let backward_plugin = self.plugin_rescan.is_some() && index > library;
            // Only a rescan of the group finds this reference, once it has
            // read the definitions of all the group's inputs.
            let rescanned =
                self.plugin_rescan.is_none() && (index > library || self.files[index].group_event_pass() != 0);
            let undefined_from = if rescanned { boundary } else { library };
            self.kept(index, other)
                && other.refs.iter().any(|reference| {
                    scan.interest.leaves(self.name_hash_keys, &scan.seen, undefined_from, dso, reference)
                        && (!backward_plugin
                            || !(settled_shared(self.files, &self.shared, &scan.kept, reference.name)
                                || scan.seen.settled_before_plugin(
                                    scan.interest
                                        .names
                                        .find(name_confirm(self.name_hash_keys, reference.name), reference.name.len()),
                                    self.plugin_rescan.as_deref(),
                                )))
                        && !self.shared_definition_before(par, scan, library, reference.name)
                })
        });
        demanded && !self.loaded_anyway(par, scan, library, dso, &mut Vec::new())
    }
    /// Whether a library read before `library` lists it in DT_NEEDED and is
    /// kept, or is itself loaded so: GNU ld then keeps `library` for no other
    /// library's reference.
    fn loaded_anyway(
        &mut self,
        par: &Par,
        scan: &DemandScan,
        library: usize,
        dso: &SharedObject<'_>,
        asked: &mut Vec<usize>,
    ) -> bool {
        let soname = dso.soname.as_slice();
        let listing: Vec<_> = (self.shared_before(library))
            .filter(|(index, by)| by.needed.contains(&soname) && !asked.contains(index))
            .collect();
        asked.extend(listing.iter().map(|&(index, _)| index));
        let unasked: Vec<_> = (listing.iter())
            .filter(|(index, by)| by.as_needed && self.known(*index).is_none())
            .map(|&(index, _)| index)
            .collect();
        self.evaluate_cached(par, &unasked, scan);
        listing.iter().any(|&(index, by)| self.kept(index, by))
            || listing.into_iter().any(|(index, by)| self.loaded_anyway(par, scan, index, by, asked))
    }
    fn evaluate_cached(&mut self, par: &Par, libraries: &[usize], scan: &DemandScan) {
        if !libraries.is_empty() {
            let mut cache = Some(scan.clone());
            self.evaluate(par, libraries, &mut cache);
        }
    }
}
