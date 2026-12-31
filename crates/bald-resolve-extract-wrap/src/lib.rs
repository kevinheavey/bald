//! The binding LLD transfers from an eager original to its wrapper.
use bald_input_types::{GsymMeta, LazySym, ObjectFile};
use bald_name_routes::Routes;
use bald_par::Once;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView};
use std::borrow::Borrow;

/// Option roots are literal except real aliases; wrapper binding is captured
/// from the original before forcing the real-name alias itself.
pub fn roots<'link, T: ExtractionInput<'link>>(
    files: &[T],
    undefined: &[bald_script_name::Name],
    wrap: &[String],
    lazy: impl Fn(&[u8]) -> bool,
) -> Vec<bald_script_name::Name> {
    let slots = slots(wrap);
    let stats = observations(files, &slots, wrap.len());
    roots_from(undefined, wrap, &slots.names, &stats, forced_names(undefined), lazy)
}

fn observations<'link, T: ExtractionInput<'link>>(
    files: &[T],
    slots: &WrapSlots<'_>,
    count: usize,
) -> Vec<BindingStats> {
    let mut stats = vec![BindingStats::default(); count];
    for file in files {
        observe(file, slots, &mut stats, |_| {});
    }
    stats
}

// A late scan asks both which originals were forced and which new
// roots were already on the command line. Share one index for large lists.
fn forced_names(undefined: &[bald_script_name::Name]) -> impl Fn(&[u8]) -> bool + '_ {
    let index = (undefined.len() > 8)
        .then(|| undefined.iter().map(bald_script_name::Name::as_bytes).collect::<rustc_hash::FxHashSet<_>>());
    move |name| match &index {
        Some(index) => index.contains(name),
        None => undefined.iter().any(|root| root.as_bytes() == name),
    }
}

/// `roots`, given each wrapped name's observations at its slot.
fn roots_from(
    undefined: &[bald_script_name::Name],
    wrap: &[String],
    slots: &rustc_hash::FxHashMap<&[u8], usize>,
    stats: &[BindingStats],
    forced: impl Fn(&[u8]) -> bool,
    lazy: impl Fn(&[u8]) -> bool,
) -> Vec<bald_script_name::Name> {
    let mut roots = explicit_roots(undefined, slots, stats);
    for name in wrap {
        let slot = slots.get(name.as_bytes()).copied().unwrap_or_else(|| unreachable!());
        if stats[slot].forces(lazy(name.as_bytes()), forced(name.as_bytes())) {
            roots.push(format!("__wrap_{name}").into());
        }
    }
    roots
}

fn explicit_roots(
    undefined: &[bald_script_name::Name],
    slots: &rustc_hash::FxHashMap<&[u8], usize>,
    stats: &[BindingStats],
) -> Vec<bald_script_name::Name> {
    let mut roots = Vec::new();
    for root in undefined {
        if let Some(original) = root.strip_prefix(b"__real_")
            && let Some(&slot) = slots.get(original)
        {
            if stats[slot].real_root() {
                roots.push(original.into());
            }
        } else {
            roots.push(root.clone());
        }
    }
    roots
}

struct WrapSlots<'a> {
    names: rustc_hash::FxHashMap<&'a [u8], usize>,
    first: [bool; 256],
    lengths: [usize; 4],
    distinct: usize,
    // All inputs in this pass share the same spellings. Only complete
    // symbol summaries need routes, so leave them unbuilt otherwise.
    routes: Once<Routes>,
}

/// Each distinct wrapped name's slot: the index of its first listing.
fn slots(names: &[String]) -> WrapSlots<'_> {
    slots_of(names.iter().map(String::as_bytes))
}

fn slots_of<'a>(names: impl Iterator<Item = &'a [u8]>) -> WrapSlots<'a> {
    let mut slots = rustc_hash::FxHashMap::default();
    let mut first = [false; 256];
    let mut lengths = [0; 4];
    let mut distinct = 0;
    for (index, name) in names.enumerate() {
        first[usize::from(name.first().copied().unwrap_or(0))] = true;
        slots.entry(name).or_insert(index);
        if distinct <= lengths.len() && !lengths[..distinct].contains(&name.len()) {
            if let Some(slot) = lengths.get_mut(distinct) {
                *slot = name.len();
            }
            distinct += 1;
        }
    }
    WrapSlots { names: slots, first, lengths, distinct, routes: Once::new() }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct BindingStats {
    definition: Option<bool>,
    dso: Option<bool>,
    strong: bool,
    weak: bool,
    dso_strong: bool,
    dso_weak: bool,
}
impl BindingStats {
    fn note(&mut self, definition: bool, strong: bool) {
        if definition {
            self.definition = Some(self.definition.unwrap_or(false) || strong);
        } else {
            self.strong |= strong;
            self.weak |= !strong;
        }
    }
    /// Fold in a later input's observations, exactly as noting them after
    /// this one's would: definitions and references accumulate, and the
    /// first shared mention keeps fixing the shared binding.
    fn absorb(&mut self, later: &Self) {
        self.definition = match (self.definition, later.definition) {
            (Some(earlier), Some(later)) => Some(earlier || later),
            (earlier, later) => earlier.or(later),
        };
        self.dso = self.dso.or(later.dso);
        self.strong |= later.strong;
        self.weak |= later.weak;
        self.dso_strong |= later.dso_strong;
        self.dso_weak |= later.dso_weak;
    }
    /// Effective definition, strong reference and weak reference.
    fn binding(&self) -> (Option<bool>, bool, bool) {
        let regular = self.strong || self.weak;
        (
            self.definition.or_else(|| (!regular).then_some(self.dso).flatten()),
            if regular { self.strong } else { self.dso_strong },
            if regular { self.weak } else { self.dso_weak },
        )
    }
    fn forces(&self, lazy: bool, forced: bool) -> bool {
        let (definition, strong, weak) = self.binding();
        definition.unwrap_or(strong || forced || lazy && !weak)
    }
    fn real_root(&self) -> bool {
        let (definition, strong, weak) = self.binding();
        definition.is_some() || strong || !weak
    }
}

/// The original spelling, definition status and strength before wrapping.
#[inline]
fn summary_binding(symbol: LazySym<'_>) -> (&[u8], bool, bool) {
    match symbol {
        LazySym::Def(name) => (name, true, false),
        LazySym::StrongDef(name) | LazySym::Common(name) => (name, true, true),
        LazySym::StrongUndef(name) => (name, false, true),
        LazySym::WeakUndef(name) => (name, false, false),
    }
}

/// Note, in order, the same eager binding observations `observe_name` makes,
/// for each wrapped name at its slot.
fn observe<'link, T: ExtractionInput<'link>>(
    file: &T,
    wrapped: &WrapSlots<'_>,
    stats: &mut [BindingStats],
    mut first: impl FnMut(usize),
) {
    // Every mention changes an empty entry. Callers that reuse the table
    // can pick up and clear just the slots this file has filled.
    fn entry<'a>(stats: &'a mut [BindingStats], slot: usize, first: &mut impl FnMut(usize)) -> &'a mut BindingStats {
        let binding = &mut stats[slot];
        if *binding == BindingStats::default() {
            first(slot);
        }
        binding
    }

    // A wrapped name starts the symbol, even on a versioned definition.
    // Test its first byte. For very few names checking prefixes here can
    // save hashing long spellings. Bound the number of prefix checks.
    let slots = &wrapped.names;
    let candidate = |tail: &[u8]| {
        wrapped.first[usize::from(tail.first().copied().unwrap_or(0))]
            && (if slots.len() <= 4 {
                slots.keys().any(|name| tail.starts_with(name))
            } else {
                wrapped.lengths.get(..wrapped.distinct).is_none_or(|lengths| {
                    lengths.iter().any(|&n| matches!(tail.get(n..), Some([] | [0, ..] | [b'@', b'@', ..])))
                })
            })
    };
    let routes = || wrapped.routes.get_or_init(|| Routes::new(slots.iter().map(|(&name, &slot)| (name, slot))));
    match file.extraction_view() {
        ExtractionView::Object(object) => {
            // Without versions a slot names the whole symbol name.
            let routes = (!object.versioned_globals && complete(object)).then(routes);
            for (index, symbol) in object.symbols[object.first_global..].iter().enumerate() {
                let definition = !symbol.is_undef();
                let slot = match (routes, object.gsym_meta.get(index)) {
                    (Some(routes), Some(meta)) => routes.find(meta.len, meta.h, || object.sym_name(symbol)),
                    _ if !object.strtab.get(symbol.st_name as usize..).is_none_or(candidate) => None,
                    _ => slots.get(symbol_name(object.global_name(object.first_global + index), definition)).copied(),
                };
                if let Some(slot) = slot {
                    entry(stats, slot, &mut first).note(definition, symbol.binding() != 2);
                }
            }
        }
        ExtractionView::Summary { syms, meta, lazy: false, .. } => {
            let routes = (meta.len() == syms.len()).then(routes);
            for (index, symbol) in syms.iter().enumerate() {
                let (name, definition, strong) = summary_binding(*symbol);
                // Only a default-version definition answers for a shorter name.
                let slot = match (routes, meta.get(index)) {
                    (Some(routes), Some(meta)) if meta.flags & GsymMeta::DEFAULT_VERSION == 0 => {
                        routes.find(meta.len, meta.h, || name)
                    }
                    _ if !candidate(name) => None,
                    _ => slots.get(symbol_name(name, definition)).copied(),
                };
                if let Some(slot) = slot {
                    entry(stats, slot, &mut first).note(definition, strong);
                }
            }
        }
        ExtractionView::Dso(library) => {
            for (&name, &slot) in slots {
                if let Some(symbol) = library.definition(name) {
                    entry(stats, slot, &mut first).dso.get_or_insert(!symbol.weak);
                }
            }
            for reference in &library.refs {
                if let Some(&slot) = slots.get(reference.name) {
                    let binding = entry(stats, slot, &mut first);
                    // The first shared mention fixes LLD's original binding,
                    // including an undefined weak symbol before a definition.
                    binding.dso.get_or_insert(reference.kind == bald_dynamic::DsoRefKind::Strong);
                    binding.dso_strong |= reference.kind == bald_dynamic::DsoRefKind::Strong;
                    binding.dso_weak |= reference.kind == bald_dynamic::DsoRefKind::Weak;
                }
            }
        }
        ExtractionView::Summary { lazy: true, .. } => {}
    }
}

pub fn forces_wrapper<'link, T: ExtractionInput<'link>>(files: &[T], name: &[u8], lazy: bool, forced: bool) -> bool {
    observe_name(files, name).forces(lazy, forced)
}

/// A forced real-name alias does not strengthen an unextracted weak Lazy.
pub fn real_root<'link, T: ExtractionInput<'link>>(files: &[T], name: &[u8]) -> bool {
    observe_name(files, name).real_root()
}
fn observe_name<'link, T: ExtractionInput<'link>>(files: &[T], name: &[u8]) -> BindingStats {
    let mut stats = BindingStats::default();
    for file in files {
        match file.extraction_view() {
            ExtractionView::Object(object) => {
                for symbol in &object.symbols[object.first_global..] {
                    if symbol_name(object.sym_name(symbol), !symbol.is_undef()) == name {
                        stats.note(!symbol.is_undef(), symbol.binding() != 2);
                    }
                }
            }
            ExtractionView::Summary { syms, lazy: false, .. } => {
                for symbol in syms {
                    let (original, definition, strong) = summary_binding(*symbol);
                    if symbol_name(original, definition) == name {
                        stats.note(definition, strong);
                    }
                }
            }
            ExtractionView::Dso(library) => {
                if let Some(symbol) = library.definition(name) {
                    stats.dso.get_or_insert(!symbol.weak);
                }
                if let Some(reference) = library.refs.iter().find(|r| r.name == name) {
                    stats.dso.get_or_insert(reference.kind == bald_dynamic::DsoRefKind::Strong);
                }
                stats.dso_weak |=
                    library.refs.iter().any(|r| r.name == name && r.kind == bald_dynamic::DsoRefKind::Weak);
                stats.dso_strong |=
                    library.refs.iter().any(|r| r.name == name && r.kind == bald_dynamic::DsoRefKind::Strong);
            }
            ExtractionView::Summary { lazy: true, .. } => {}
        }
    }
    stats
}

/// Each deferred name is demanded once, even when an input's versioned
/// spelling differs from the symbol-table alias that satisfied it.
///
/// One value serves one selection: its inputs and wrapped names never
/// change, so what they say about the wrapped names is read once.
#[derive(Default)]
pub struct RealRoots {
    seeded: rustc_hash::FxHashSet<bald_script_name::Name>,
    /// By wrapped-name index, `real_root` over every input.
    real: Option<Vec<bool>>,
    /// Each input's observations of the wrapped names once it is live, as
    /// (slot, observations) pairs that differ from none.
    observed: Vec<Option<Vec<(usize, BindingStats)>>>,
    /// Each input's real-name reads and definitions once it is live.
    read: Vec<Option<RealFacts>>,
}
impl RealRoots {
    pub fn demand<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        files: &[T],
        live: &[bool],
        wrap: &[String],
    ) -> Vec<bald_script_name::Name> {
        if wrap.is_empty() {
            return Vec::new();
        }
        let originals = originals(wrap);
        let routes = Once::new();
        let Self { seeded, real, read, .. } = self;
        read.resize_with(files.len(), || None);
        fill_new(par, files, live, read, || (), |(), file| real_facts(file, &originals, &routes));
        let facts = read.iter().zip(live).filter(|(_, live)| **live).filter_map(|(facts, _)| facts.as_ref());
        let mut roots = late_roots_from(wrap, facts, |index| {
            real.get_or_insert_with(|| {
                use rayon::prelude::*;
                let slots = slots(wrap);
                let empty = || vec![BindingStats::default(); wrap.len()];
                // `absorb` folds a later input in as noting it after would,
                // and rayon reduces adjacent runs in order.
                let stats = (par.iter(files).with_min_len(64))
                    .fold(empty, |mut stats, file| {
                        observe(file, &slots, &mut stats, |_| {});
                        stats
                    })
                    .reduce(empty, |mut earlier, later| {
                        earlier.iter_mut().zip(&later).for_each(|(earlier, later)| earlier.absorb(later));
                        earlier
                    });
                wrap.iter().map(|name| stats[slots.names[name.as_bytes()]].real_root()).collect()
            })[index]
        });
        roots.retain(|name| seeded.insert(name.clone()));
        roots
    }
}

/// Record `read` for each live input not yet recorded, in parallel.
fn fill_new<'link, T: ExtractionInput<'link>, F: Send, S>(
    par: &bald_par::Par,
    files: &[T],
    live: &[bool],
    recorded: &mut [Option<F>],
    init: impl Fn() -> S + Sync + Send,
    read: impl Fn(&mut S, &T) -> F + Sync,
) {
    use rayon::prelude::*;
    (par.iter_mut(recorded).zip(files).zip(live))
        .with_min_len(64)
        .filter(|((recorded, _), live)| **live && recorded.is_none())
        .for_each_init(init, |scratch, ((recorded, file), _)| *recorded = Some(read(scratch, file)));
}

/// Real-name demands are applied after the original input scan.
pub fn late_roots<'link, T: ExtractionInput<'link>>(
    files: &[T],
    live: &[bool],
    wrap: &[String],
) -> Vec<bald_script_name::Name> {
    if wrap.is_empty() {
        return Vec::new();
    }
    let originals = originals(wrap);
    let routes = Once::new();
    let facts =
        (files.iter().zip(live)).filter(|(_, live)| **live).map(|(file, _)| real_facts(file, &originals, &routes));
    late_roots_from(wrap, facts, |index| real_root(files, wrap[index].as_bytes()))
}

/// Each wrapped name's index; a repeated name keeps its last.
fn originals(wrap: &[String]) -> rustc_hash::FxHashMap<&[u8], usize> {
    wrap.iter().enumerate().map(|(index, name)| (name.as_bytes(), index)).collect()
}

/// What one input says about real-name demand, by wrapped-name index.
struct RealFacts {
    /// The originals it reads through `__real_` references.
    reads: Vec<usize>,
    defines: Vec<usize>,
}

fn real_facts<'link, T: ExtractionInput<'link>>(
    file: &T,
    originals: &rustc_hash::FxHashMap<&[u8], usize>,
    shared: &Once<(Routes, Routes)>,
) -> RealFacts {
    let mut facts = RealFacts { reads: Vec::new(), defines: Vec::new() };
    // Both facts match whole names, versioned or not.
    let routes = || {
        shared.get_or_init(|| {
            let reals: Vec<Vec<u8>> = originals.keys().map(|name| [b"__real_".as_slice(), name].concat()).collect();
            let reads = (reals.iter().zip(originals.values())).map(|(real, &index)| (real.as_slice(), index));
            let defines = originals.iter().map(|(&name, &index)| (name, index));
            (Routes::new(reads), Routes::new(defines))
        })
    };
    let mut note =
        |(reads, defines): &(Routes, Routes), meta: &GsymMeta, undefined: bool, name: &dyn Fn() -> &'link [u8]| {
            if undefined && let Some(index) = reads.find(meta.len, meta.h, name) {
                facts.reads.push(index);
            } else if !undefined && let Some(index) = defines.find(meta.len, meta.h, name) {
                facts.defines.push(index);
            }
        };
    let view = match file.extraction_view() {
        ExtractionView::Object(object) if complete(object) => {
            let routes = routes();
            for (symbol, meta) in object.symbols[object.first_global..].iter().zip(object.gsym_meta) {
                note(routes, meta, symbol.is_undef(), &|| object.sym_name(symbol));
            }
            return facts;
        }
        ExtractionView::Summary { syms, meta, .. } if meta.len() == syms.len() => {
            let routes = routes();
            for (symbol, meta) in syms.iter().zip(meta) {
                let name = symbol.name();
                note(routes, meta, matches!(symbol, LazySym::StrongUndef(_) | LazySym::WeakUndef(_)), &|| name);
            }
            return facts;
        }
        view @ (ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_)) => view,
    };
    let mut read = |name: &[u8]| {
        if let Some(name) = name.strip_prefix(b"__real_")
            && let Some(&index) = originals.get(name)
        {
            facts.reads.push(index);
        }
    };
    let mut define = |name: &[u8]| {
        if let Some(&index) = originals.get(name) {
            facts.defines.push(index);
        }
    };
    match view {
        ExtractionView::Object(object) => {
            for symbol in &object.symbols[object.first_global..] {
                // Test the prefix in place before measuring the (long) name.
                if !symbol.is_undef() {
                    define(object.sym_name(symbol));
                } else if object.strtab.get(symbol.st_name as usize..).is_none_or(|tail| tail.starts_with(b"__real_")) {
                    read(object.sym_name(symbol));
                }
            }
        }
        ExtractionView::Summary { syms, .. } => {
            for symbol in syms {
                match symbol {
                    LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) => define(name),
                    LazySym::StrongUndef(name) | LazySym::WeakUndef(name) => read(name),
                }
            }
        }
        ExtractionView::Dso(library) => {
            for reference in &library.refs {
                read(reference.name);
            }
            for name in originals.keys() {
                if library.definition(name).is_some() {
                    define(name);
                }
            }
        }
    }
    facts
}

/// The originals some live input reads through `__real_` that no live
/// input defines and whose real alias may be forced (`real`, by index).
/// LLD preserves a regular undefined binding when adding the late demand.
fn late_roots_from<F: Borrow<RealFacts>>(
    wrap: &[String],
    facts: impl Iterator<Item = F>,
    mut real: impl FnMut(usize) -> bool,
) -> Vec<bald_script_name::Name> {
    let mut demanded = vec![false; wrap.len()];
    let mut defined = vec![false; wrap.len()];
    for facts in facts {
        let facts = facts.borrow();
        facts.reads.iter().for_each(|&index| demanded[index] = true);
        facts.defines.iter().for_each(|&index| defined[index] = true);
    }
    (wrap.iter().enumerate())
        .filter(|&(index, _)| demanded[index] && !defined[index] && real(index))
        .map(|(_, name)| name.as_str().into())
        .collect()
}

/// Script reads only fetch names still undefined after the input scan.
pub fn unresolved_roots<'link, T: ExtractionInput<'link>>(
    files: &[T],
    live: &[bool],
    names: &[bald_script_name::Name],
) -> Vec<bald_script_name::Name> {
    if names.is_empty() {
        return Vec::new();
    }
    let mut pending: rustc_hash::FxHashSet<_> = names.iter().map(|n| n.as_bytes()).collect();
    for (i, file) in files.iter().enumerate() {
        if !live[i] {
            continue;
        }
        match file.extraction_view() {
            ExtractionView::Object(object) => {
                for sym in &object.symbols[object.first_global..] {
                    if !sym.is_undef() {
                        pending.remove(object.sym_name(sym));
                    }
                }
            }
            ExtractionView::Summary { syms, .. } => {
                for sym in syms {
                    match sym {
                        LazySym::Def(n) | LazySym::StrongDef(n) | LazySym::Common(n) => {
                            pending.remove(n);
                        }
                        LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => {}
                    }
                }
            }
            ExtractionView::Dso(dso) => {
                pending.retain(|n| dso.definition(n).is_none());
            }
        }
    }
    names.iter().filter(|n| pending.remove(n.as_bytes())).cloned().collect()
}

/// Treat extracted member summaries as regular definitions when measuring binding.
struct LiveInput<'a, T>(&'a T);
impl<'link, T: ExtractionInput<'link>> ExtractionInput<'link> for LiveInput<'_, T> {
    fn extraction_view(&self) -> ExtractionView<'_, 'link> {
        match self.0.extraction_view() {
            ExtractionView::Summary { name, data, syms, meta, .. } => {
                ExtractionView::Summary { name, data, syms, meta, lazy: false }
            }
            other @ (ExtractionView::Object(_) | ExtractionView::Dso(_)) => other,
        }
    }
}
impl RealRoots {
    pub fn wrappers<'link, T: ExtractionInput<'link>>(
        &mut self,
        par: &bald_par::Par,
        undefined: &[bald_script_name::Name],
        files: &[T],
        live: &[bool],
        wrap: &[String],
        lazy: impl Fn(&[u8]) -> bool,
    ) -> Vec<bald_script_name::Name> {
        let slots = slots(wrap);
        self.observed.resize_with(files.len(), || None);
        fill_new(par, files, live, &mut self.observed, Vec::new, |stats, file| {
            stats.resize(wrap.len(), BindingStats::default());
            let mut seen = Vec::new();
            observe(&LiveInput(file), &slots, stats, |slot| seen.push((slot, BindingStats::default())));
            // Only observations of the same name must stay in input order.
            for (slot, binding) in &mut seen {
                *binding = std::mem::take(&mut stats[*slot]);
            }
            seen
        });
        let mut stats = vec![BindingStats::default(); wrap.len()];
        let observed = self.observed.iter().zip(live).filter(|(_, live)| **live);
        for (slot, seen) in observed.filter_map(|(observed, _)| observed.as_ref()).flatten() {
            stats[*slot].absorb(seen);
        }
        let forced = forced_names(undefined);
        let mut roots = roots_from(undefined, wrap, &slots.names, &stats, &forced, lazy);
        // Initial option roots have already had their unused-root policy.
        // Only newly synthesized wrapper demands belong in the late drain.
        roots.retain(|name| !forced(name.as_bytes()) && self.seeded.insert(name.clone()));
        roots
    }
}

pub fn option_roots<'link, T: ExtractionInput<'link>>(
    files: &[T],
    undefined: &[bald_script_name::Name],
    wrap: &[String],
) -> Vec<bald_script_name::Name> {
    // A real name repeated by -u asks the same question. Visit the inputs
    // once, and only ask each shared library about requested originals.
    let originals = || undefined.iter().filter_map(|root| root.strip_prefix(b"__real_"));
    if originals().nth(1).is_some() && !wrap.iter().any(String::is_empty) {
        let mut requested = originals().collect::<rustc_hash::FxHashSet<_>>();
        let slots = slots_of(wrap.iter().map(String::as_bytes).filter(|name| requested.remove(*name)));
        if slots.names.is_empty() {
            return undefined.to_vec();
        }
        let stats = observations(files, &slots, slots.names.len());
        return explicit_roots(undefined, &slots.names, &stats);
    }
    undefined
        .iter()
        .filter_map(|root| {
            if let Some(original) = root.strip_prefix(b"__real_")
                && wrap.iter().any(|name| name.as_bytes() == original)
            {
                real_root(files, original).then(|| original.into())
            } else {
                Some(root.clone())
            }
        })
        .collect()
}

/// A defined original gives even its weak IR uses a defined wrapper binding.
/// GNU plugin codegen applies wrapping after combining the IR units.
pub fn plugin_roots<'link, T: ExtractionInput<'link>>(
    files: &[T],
    initial: &[bald_script_name::Name],
    wrap: &[String],
) -> Vec<bald_script_name::Name> {
    let mut weak = rustc_hash::FxHashSet::default();
    for file in files.iter().filter(|file| file.is_plugin_input()) {
        if let ExtractionView::Summary { syms, lazy: false, .. } = file.extraction_view() {
            weak.extend(syms.iter().filter_map(|symbol| {
                if let bald_input_types::LazySym::WeakUndef(name) = symbol { Some(*name) } else { None }
            }));
        }
    }
    let mut roots = Vec::new();
    for name in wrap {
        if weak.contains(name.as_bytes()) && observe_name(files, name.as_bytes()).binding().0 == Some(true) {
            roots.push(format!("__wrap_{name}").into());
        }
    }
    if !roots.is_empty() {
        roots.extend_from_slice(initial);
    }
    roots
}

// LLD inserts default-version definitions under their plain spelling.
fn symbol_name(name: &[u8], definition: bool) -> &[u8] {
    if definition && let Some((base, _)) = bald_input_types::split_default_version(name) { base } else { name }
}

/// Whether every global of `object` has its parse-time name metadata.
fn complete(object: &ObjectFile) -> bool {
    object.gsym_meta.len() == object.symbols.len() - object.first_global
}
