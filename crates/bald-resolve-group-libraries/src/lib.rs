//! GNU ld's --as-needed libraries in a group: the group pass at which each is kept.
use bald_input_name::NameHashKeys;
use bald_input_types::LazySym;
use bald_resolve_extract_chosen::Chosen;
use bald_resolve_extract_demand::{DemandScan, as_needed_libraries_demanded, at_group_read, at_read_with_kept};
use bald_resolve_extract_demand_interest::groups::FixedInputs;
use bald_resolve_extract_seed_inputs::FileSeed;
use bald_resolve_extract_types::group_input::Input;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_lazy_table::LazyTable;
use bald_resolve_scan_order::Visit;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;
/// The last query point, the shown inputs by read, and how far the shown
/// inputs and the members (by visit) are reached.
type Window = (Visit, Vec<(Visit, usize)>, usize, usize);
#[derive(Default)]
pub struct Libraries {
    pub passes: Vec<Option<u32>>,
    scan: Option<Box<Option<DemandScan>>>,
}
impl Libraries {
    pub fn new<'link, T: ExtractionInput<'link>>(
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        seeds: &[FileSeed<'link, '_>],
        lazy: &LazyTable,
        live: &[bool],
        scan: &mut Option<DemandScan>,
    ) -> Self {
        Self::select(par, keys, files, seeds, lazy, (live, None), scan)
    }

    /// The caller can supply a fixed set of roots for a final native selection.
    pub fn select<'link, T: ExtractionInput<'link>>(
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        seeds: &[FileSeed<'link, '_>],
        lazy: &LazyTable,
        (live, fixed): (&[bool], Option<FixedInputs<'_>>),
        scan: &mut Option<DemandScan>,
    ) -> Self {
        if lazy.order().is_lld()
            || !lazy.order().has_explicit_groups()
            || !files.iter().zip(seeds).any(|(file, seed)| {
                file.grouped() && seed.as_needed && (!seed.queue().is_empty() || !seed.codegen_shadows.is_empty())
            })
        {
            return Self::default();
        }
        let common = par.iter(files).zip(par.iter(live)).any(|(file, &live)| {
            live && match file.extraction_view() {
                ExtractionView::Object(obj) => obj.symbols.iter().skip(obj.first_global).any(|s| s.is_common()),
                ExtractionView::Summary { syms, .. } => syms.iter().any(|s| matches!(s, LazySym::Common(_))),
                ExtractionView::Dso(_) => false,
            }
        });
        let mut result = Self {
            passes: seeds.iter().map(|seed| (!seed.as_needed).then_some(0)).collect(),
            scan: Some(DemandScan::group_scan(par, keys, files, live, scan, fixed)),
        };
        let mut kept = Vec::new();
        let mut views = result.inputs(files);
        if let Some(group) = result.scan.as_deref_mut().and_then(Option::as_mut) {
            group.prepare_first_reads(par, keys, &views, live);
            if let Some(scan) = scan {
                scan.share_referrers(group);
            }
        }
        for (input, seed) in seeds.iter().enumerate().filter(|(_, seed)| seed.as_needed) {
            views[input].visible = true;
            let scan = result.scan.as_deref_mut().unwrap();
            let needed = at_read_with_kept(par, keys, &views, input, live, scan, &kept)
                && (seed.no_earlier_provider
                    || needed_past_archives(par, keys, (&views, input, live), lazy, scan, &kept));
            result.passes[input] = needed.then_some(0);
            kept.extend((needed && !common).then_some(input));
            views[input].visible = needed;
        }
        if let Some(group) = result.scan.as_deref_mut().and_then(Option::as_mut) {
            group.unfocus();
        }
        result
    }
    pub fn inputs<'a, T>(&self, files: &'a [T]) -> Vec<Input<'a, T>> {
        files
            .iter()
            .zip(&self.passes)
            .map(|(file, &pass)| Input { file, visible: pass.is_some(), pass: pass.unwrap_or(0) })
            .collect()
    }
    /// Take those that the selection `chosen` ended with needs out of
    /// `libraries`, given its live inputs and backward loads.
    #[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
    pub fn drop_needed<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        lazy: &LazyTable,
        (live, load_at, chosen): (&[bool], &[(usize, usize)], &Chosen<'_>),
        scan: &Option<DemandScan>,
        libraries: &mut Vec<usize>,
    ) {
        if libraries.is_empty() {
            return;
        }
        libraries.sort_unstable();
        libraries.dedup();
        let mut scan = scan.as_ref().map(|scan| scan.after_loads(load_at));
        let mut plain = as_needed_libraries_demanded(par, keys, files, libraries, live, &mut scan).into_iter();
        libraries.retain(|&library| {
            let plain = plain.next() == Some(true);
            !self.still_needs(par, keys, files, lazy, (live, chosen), library).unwrap_or(plain)
        });
    }
    /// Whether the selection `chosen` ended with needs `library`, at the pass
    /// of its group that keeps it as far as is known: what `update` asked of
    /// an earlier selection. `None` for a library it does not ask about.
    fn still_needs<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        lazy: &LazyTable,
        (live, chosen): (&[bool], &Chosen<'_>),
        library: usize,
    ) -> Option<bool> {
        let pass = (*self.passes.get(library)?)?;
        let visits = chosen.visits().filter(|_| files[library].grouped())?;
        let read = |index: usize, pass: u32| lazy.order().read(index).with_group_pass(pass);
        let at = read(library, pass);
        let mut views = self.inputs(files);
        for (index, view) in views.iter_mut().enumerate() {
            view.visible = index == library || view.visible && read(index, view.pass) <= at;
        }
        let before: Vec<bool> = (views.iter().enumerate())
            .map(|(index, view)| {
                live[index]
                    && match view.extraction_view() {
                        ExtractionView::Summary { lazy: true, .. } => view.visible && visits[index] <= at,
                        ExtractionView::Object(_) | ExtractionView::Summary { .. } => true,
                        ExtractionView::Dso(_) => false,
                    }
            })
            .collect();
        let scan = self.scan.as_deref_mut()?;
        scan.as_mut()?.prepare_group_query(&before);
        Some(at_group_read(par, keys, &views, (library, &mut Default::default()), &before, scan))
    }
    /// `library` is read from this pass of its group on.
    #[inline(always)]
    fn show(&mut self, library: usize, pass: u32) {
        self.passes[library] = Some(pass);
    }
    pub fn update<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        keys: &NameHashKeys,
        files: &[T],
        lazy: &LazyTable,
        live: &[bool],
        chosen: &Chosen<'_>,
    ) -> bool {
        let Some(visits) = chosen.visits().filter(|_| !self.passes.is_empty()) else {
            return false;
        };
        let never = self.scan.as_deref_mut().and_then(Option::as_mut).map(|scan| scan.focus_on(par, keys, files, live));
        let mut changed = false;
        let mut last_by_rank: FxHashMap<u32, u32> = FxHashMap::default();
        for visit in visits {
            let (rank, pass) = visit.group_pass();
            let last = last_by_rank.entry(rank).or_insert(0);
            *last = (*last).max(pass);
        }
        let last_pass = visits.iter().map(|visit| visit.group_pass().1).max().unwrap_or(0) + 1;
        let reads: Vec<_> = (0..files.len()).map(|index| lazy.order().read(index)).collect();
        let kinds: Vec<(bool, bool)> = (files.iter())
            .map(|file| match file.extraction_view() {
                ExtractionView::Summary { lazy: true, .. } => (true, false),
                ExtractionView::Dso(_) => (false, true),
                ExtractionView::Object(_) | ExtractionView::Summary { .. } => (false, false),
            })
            .collect();
        let mut before = vec![false; files.len()];
        let mut views = self.inputs(files);
        // Members in the order their visits come: a later query point
        // reaches more of them.
        let mut by_visit: Vec<(Visit, usize)> =
            (0..files.len()).filter(|&index| kinds[index].0).map(|index| (visits[index], index)).collect();
        by_visit.sort_unstable();
        // The views and `before` of the last query point, and the shown inputs
        // by read; `None` once a library is kept.
        let mut window: Option<Window> = None;
        let mut settled = bald_resolve_demand_state::definers::Settled::default();
        for pass in 0..=last_pass {
            for (input, file) in files.iter().enumerate() {
                if self.passes[input].is_some() || !file.grouped() || never.as_ref().is_some_and(|never| never[input]) {
                    continue;
                }
                let rank = reads[input].group_pass().0;
                if pass > last_by_rank.get(&rank).copied().unwrap_or(0) + 1 {
                    continue;
                }
                let at = reads[input].with_group_pass(pass);
                let joins = |index: usize, visible: bool| {
                    let (member, dso) = kinds[index];
                    live[index] && (!member || visits[index] <= at) && visible && !dso
                };
                match &mut window {
                    // Within a pass the query point only moves on: only
                    // inputs it passes since the last one change.
                    Some((last, by_read, read, visit)) if *last <= at => {
                        while let Some(&(key, index)) = by_read.get(*read).filter(|&&(key, _)| key <= at) {
                            views[index].visible = true;
                            before[index] = joins(index, key <= at);
                            *read += 1;
                        }
                        while let Some(&(_, index)) = by_visit.get(*visit).filter(|&&(key, _)| key <= at) {
                            before[index] = joins(index, views[index].visible);
                            *visit += 1;
                        }
                        *last = at;
                    }
                    _ => {
                        let mut by_read = Vec::new();
                        for (index, (view, before)) in views.iter_mut().zip(&mut before).enumerate() {
                            let (shown, pass) = (self.passes[index].is_some(), self.passes[index].unwrap_or(0));
                            let key = reads[index].with_group_pass(pass);
                            view.visible = shown && key <= at;
                            view.pass = pass;
                            *before = joins(index, view.visible);
                            if shown {
                                by_read.push((key, index));
                            }
                        }
                        by_read.sort_unstable();
                        let read = by_read.partition_point(|&(key, _)| key <= at);
                        let visit = by_visit.partition_point(|&(key, _)| key <= at);
                        window = Some((at, by_read, read, visit));
                    }
                }
                views[input].visible = true;
                views[input].pass = pass;
                let scan = self.scan.as_deref_mut().unwrap();
                scan.as_mut().unwrap().prepare_group_query(&before);
                let kept = at_group_read(par, keys, &views, (input, &mut settled), &before, scan);
                (views[input].visible, views[input].pass) = (false, 0);
                if kept {
                    self.show(input, pass);
                    changed = true;
                    window = None;
                }
            }
        }
        if let Some(scan) = self.scan.as_deref_mut().and_then(Option::as_mut) {
            scan.unfocus();
        }
        changed
    }
}
/// Whether library `input`, needed at its first read as far as the eager
/// inputs show, is so whatever the archives before it define. If not, only
/// a selection tells: `update` asks of each.
fn needed_past_archives<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    keys: &NameHashKeys,
    (files, input, live): (&[T], usize, &[bool]),
    lazy: &LazyTable,
    scan: &Option<DemandScan>,
    kept: &[usize],
) -> bool {
    let ExtractionView::Dso(dso) = files[input].extraction_view() else {
        return true;
    };
    let provided: Vec<(&[u8], usize, bool)> = (dso.defs.keys())
        .filter(|name| lazy.entry_by_name(keys, name).is_some_and(|entry| entry.first_member(lazy).index() < input))
        .map(|&name| (name, input, true))
        .collect();
    if provided.is_empty() {
        return true;
    }
    let mut scan = scan.clone();
    if let Some(scan) = &mut scan {
        scan.unfocus();
        scan.script_events(keys, &provided);
    }
    at_read_with_kept(par, keys, files, input, live, &mut scan, kept)
}
/// A selection's live inputs, extraction order and recorded triggers.
type Selected<'s> = (&'s [bool], &'s [usize], Option<&'s [(usize, usize)]>);
/// Whether showing the libraries `kept` newly keeps leaves the last
/// selection: none brings references to unread members, and none defines a
/// name that drew a selected member in (any of its names when no trigger is
/// known) or that a selected member holds as COMMON. Then replaying the
/// drain draws in the same members in the same order.
pub fn selection_stands<'a, 'link: 'a, T: ExtractionInput<'link>>(
    (keys, files, seeds, lazy): (&NameHashKeys, &[T], &[FileSeed<'link, '_>], &'a LazyTable),
    kept: &[usize],
    (live, order, triggers): Selected<'_>,
    entries: impl Fn(usize) -> &'a [Option<bald_resolve_lazy_table::EntryRef<'a>>],
) -> bool {
    let mut defined = rustc_hash::FxHashSet::default();
    for &library in kept {
        let ExtractionView::Dso(dso) = files[library].extraction_view() else {
            return false;
        };
        if seeds[library].queue().iter().any(|entry| !live[entry.target()]) {
            return false;
        }
        defined.extend(dso.defs.keys().filter_map(|name| lazy.entry_by_name(keys, name)).map(|entry| entry.key()));
    }
    let mut trigger = vec![usize::MAX; if triggers.is_some() { files.len() } else { 0 }];
    for &(member, key) in triggers.unwrap_or_default() {
        trigger[member] = key;
    }
    !order.iter().any(|&member| {
        let ExtractionView::Summary { syms, lazy: true, .. } = files[member].extraction_view() else {
            return false;
        };
        let key = trigger.get(member).copied().unwrap_or(usize::MAX);
        syms.iter().zip(entries(member)).any(|(symbol, entry)| {
            entry.is_some_and(|entry| {
                defined.contains(&entry.key())
                    && (key == usize::MAX || entry.key() == key || matches!(symbol, LazySym::Common(_)))
            })
        })
    })
}
