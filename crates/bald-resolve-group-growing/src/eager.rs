//! Eager symbol events shared by all GNU group-pass trackers.
use crate::{EagerEvent, EagerName, Event};
use bald_elf_abi::Sym;
use bald_input_name::NameHashKeys;
use bald_input_types::{GsymMeta, LazyRows, LazySym, ObjectFile};
use bald_par::ParIteratorExt;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use bald_resolve_scan_order::{ScanOrder, Visit};
pub fn collect<'link, T: ExtractionInput<'link> + Sync, R: Fn(&[u8]) -> Option<&'link [u8]> + Sync>(
    par: &bald_par::Par,
    files: &[T],
    order: &ScanOrder,
    keys: Option<&NameHashKeys>,
    rename: &R,
) -> Vec<EagerEvent<'link>> {
    collect_where(par, files, order, keys, rename, &every_name)
}
fn every_name(_: &EagerName<'_>) -> bool {
    true
}
/// The events of [`collect`] whose names `keep` takes: of all that large
/// shared libraries define, archives ask for few.
pub fn collect_where<'link, T, R, K>(
    par: &bald_par::Par,
    files: &[T],
    order: &ScanOrder,
    keys: Option<&NameHashKeys>,
    rename: &R,
    keep: &K,
) -> Vec<EagerEvent<'link>>
where
    T: ExtractionInput<'link> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    K: Fn(&EagerName<'link>) -> bool + Sync,
{
    let rules = (keys, rename, keep);
    if files.len() > 1 && rayon::current_num_threads() > 1 {
        in_scan_order(par, events_by_file(par, files, order, rules))
    } else {
        let mut events = Vec::new();
        for (index, file) in files.iter().enumerate() {
            file_events(par, file, order.read(index), rules, &mut events);
        }
        events.sort_by_key(|(visit, _, _)| *visit);
        events
    }
}

fn events_by_file<'link, T, R, K>(
    par: &bald_par::Par,
    files: &[T],
    order: &ScanOrder,
    rules: Rules<'_, R, K>,
) -> Vec<Vec<EagerEvent<'link>>>
where
    T: ExtractionInput<'link> + Sync,
    R: Fn(&[u8]) -> Option<&'link [u8]> + Sync,
    K: Fn(&EagerName<'link>) -> bool + Sync,
{
    use rayon::prelude::*;
    let mut inputs = vec![Vec::new(); files.len()];
    let each: &mut [Vec<EagerEvent<'link>>] = &mut inputs;
    par.iter_mut(each).enumerate().for_each_par(|par, (index, events)| {
        file_events(par, &files[index], order.read(index), rules, events);
    });
    inputs
}

/// The events of all inputs. Those of one input share its visit, so ordering inputs orders events.
fn in_scan_order<'link>(par: &bald_par::Par, mut inputs: Vec<Vec<EagerEvent<'link>>>) -> Vec<EagerEvent<'link>> {
    inputs.retain(|events| !events.is_empty());
    inputs.sort_by_key(|events| events[0].0);
    bald_parallel_write::par_flatten(par, inputs)
}

/// The hash keys, how references are renamed, and which names to keep.
type Rules<'a, R, K> = (Option<&'a NameHashKeys>, &'a R, &'a K);

/// Add the events of one input, which GNU ld reads at `visit` in the first pass.
fn file_events<'link, T, R, K>(
    par: &bald_par::Par,
    file: &T,
    visit: Visit,
    rules: Rules<'_, R, K>,
    eager: &mut Vec<EagerEvent<'link>>,
) where
    T: ExtractionInput<'link>,
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    K: Fn(&EagerName<'link>) -> bool,
{
    match file.extraction_view() {
        ExtractionView::Object(object) => {
            object_events(object, visit.with_group_pass(file.group_event_pass()), rules, eager);
        }
        ExtractionView::Summary { lazy: true, .. } => {}
        ExtractionView::Summary { syms, meta, .. } => {
            summary_events(syms, meta, visit.with_group_pass(file.group_event_pass()), rules, eager);
        }
        ExtractionView::Dso(dso) => {
            let kept = file.group_input_kept();
            library_events(par, (dso, kept), visit.with_group_pass(file.group_event_pass()), rules, eager);
        }
    }
}

fn object_events<'link, R, K>(
    object: &ObjectFile<'link>,
    visit: Visit,
    rules: Rules<'_, R, K>,
    eager: &mut Vec<EagerEvent<'link>>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    K: Fn(&EagerName<'link>) -> bool,
{
    let Some(globals) = object.symbols.get(object.first_global..) else { return };
    for (offset, symbol) in globals.iter().enumerate() {
        let (name, cached) = match rules.0 {
            Some(keys) => {
                let (name, _, confirm) = object.sym_name_hashed2_at(keys, object.first_global + offset);
                (name, Some(confirm))
            }
            None => (object.sym_name(symbol), None),
        };
        add_event(name, object_event(symbol), cached, visit, rules, eager);
    }
}

fn summary_events<'link, R, K>(
    syms: LazyRows<'link>,
    meta: &[GsymMeta],
    visit: Visit,
    rules: Rules<'_, R, K>,
    eager: &mut Vec<EagerEvent<'link>>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    K: Fn(&EagerName<'link>) -> bool,
{
    for (index, symbol) in syms.iter().enumerate() {
        let cached = meta.get(index).map(|meta| meta.c);
        let (name, kind) = match symbol {
            LazySym::StrongUndef(name) => (name, Event::StrongReference),
            LazySym::WeakUndef(name) => (name, Event::WeakReference),
            LazySym::Common(name) => (name, Event::Common),
            LazySym::Def(name) => (name, Event::WeakDefinition),
            LazySym::StrongDef(name) => (name, Event::StrongDefinition),
        };
        add_event(name, kind, cached, visit, rules, eager);
    }
}

fn library_events<'link, R, K>(
    par: &bald_par::Par,
    (dso, kept): (&bald_dynamic::SharedObject<'link>, bool),
    visit: Visit,
    rules: Rules<'_, R, K>,
    eager: &mut Vec<EagerEvent<'link>>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    K: Fn(&EagerName<'link>) -> bool,
{
    if dso.as_needed && !kept {
        return;
    }
    for reference in &dso.refs {
        let strong = reference.kind == bald_dynamic::DsoRefKind::Strong;
        let kind = if strong { Event::StrongReference } else { Event::WeakReference };
        add_event(reference.name, kind, None, visit, rules, eager);
    }
    let confirms = rules.0.and_then(|keys| dso.defs.confirms(par, keys));
    for (at, &name) in dso.defs.keys().enumerate() {
        add_event(name, Event::StrongDefinition, confirms.map(|confirms| confirms[at]), visit, rules, eager);
    }
}

#[inline]
fn add_event<'link, R, K>(
    name: &'link [u8],
    kind: Event,
    cached: Option<u64>,
    visit: Visit,
    (keys, rename, keep): Rules<'_, R, K>,
    eager: &mut Vec<EagerEvent<'link>>,
) where
    R: Fn(&[u8]) -> Option<&'link [u8]>,
    K: Fn(&EagerName<'link>) -> bool,
{
    let renamed = match kind {
        Event::StrongReference | Event::WeakReference => rename(name),
        Event::Common | Event::StrongDefinition | Event::WeakDefinition => None,
    };
    let name = EagerName::new(keys, name, cached, renamed);
    if keep(&name) {
        eager.push((visit, name, kind));
    }
}

/// What a global symbol of an object does.
#[inline]
fn object_event(symbol: &Sym) -> Event {
    let weak = symbol.binding() == bald_elf_types::STB_WEAK;
    if symbol.is_undef() {
        if weak { Event::WeakReference } else { Event::StrongReference }
    } else if symbol.is_common() {
        Event::Common
    } else if weak {
        Event::WeakDefinition
    } else {
        Event::StrongDefinition
    }
}

/// A lone explicit archive group needs rank tracking only for weak-to-COMMON growth.
pub fn has_weak_definition<'link, T: ExtractionInput<'link>>(files: &[T]) -> bool {
    files.iter().any(|file| match file.extraction_view() {
        ExtractionView::Object(object) => object.symbols[object.first_global..]
            .iter()
            .any(|symbol| !symbol.is_undef() && symbol.binding() == bald_elf_types::STB_WEAK),
        ExtractionView::Summary { syms, .. } => syms.iter().any(|symbol| matches!(symbol, LazySym::Def(_))),
        ExtractionView::Dso(_) => false,
    })
}

/// Retained --as-needed input events, released at its actual group visit.
pub fn dso_symbols<'link>(dso: &bald_dynamic::SharedObject<'link>) -> Vec<LazySym<'link>> {
    dso.refs
        .iter()
        .map(|reference| {
            if reference.kind == bald_dynamic::DsoRefKind::Strong {
                LazySym::StrongUndef(reference.name)
            } else {
                LazySym::WeakUndef(reference.name)
            }
        })
        .chain(dso.defs.keys().copied().map(LazySym::StrongDef))
        .collect()
}
