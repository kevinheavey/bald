#![forbid(unsafe_code)]
//! Select LLD archive members by following references in input order.
//!
//! Build a table for names defined by archives. In parallel, turn the
//! definitions and references in each input into small indices into that
//! table. The ordered walk then touches only those indices and one word
//! of state per name. It publishes each group of newly selected members
//! for parsing while it continues the walk.
//!
//! When an input loads, its definitions take effect before its references.
//! A reference to a previously seen provider loads it immediately. Resume
//! the referring input only after the new member and its dependencies.
//! A reference with no provider yet waits for the first definition.
//! This is the stack discipline used by Yauld's resolveStack.
//!
//! Scripts, LTO, --wrap, versioned archive names, COMMON upgrades and
//! unsupported shared-library interactions go to the general engine.

use bald_dynamic::DsoRefKind;
use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazyKind, LazyRows, ObjectFile};
use bald_par::{Mutex, Par};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots, Selection};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{
    AtomicU32, AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
};

/// Parse a few members in each task to amortize scheduling.
const PARSE_RUN: usize = 4;
const PREFETCH: usize = 16;

fn eligible<'link, T: ExtractionInput<'link>>(par: &Par, files: &[T], roots: &Roots<'_>) -> bool {
    if !roots.ld_lld
        || roots.expressions.is_some_and(|plan| {
            !(plan.reads.is_empty()
                && plan.externs.is_empty()
                && plan.openings.is_empty()
                && plan.provides.is_empty()
                && plan.late_names.is_empty())
        })
        || !roots.definitions.is_empty()
        || !roots.wrap.is_empty()
        || roots.lto.count != 0
        || roots.lto.ir.is_some()
        || !roots.lto.libcalls.is_empty()
        // An archive's definition never upgrades a COMMON (lld's default).
        || !roots.keep_commons
        || roots.record_load_order
        || !roots.excluded_libraries.is_empty()
        || bald_env::ordered_drain()
        || bald_env::no_onepass()
    {
        return false;
    }
    par.iter(files).all(|file| {
        // lld ignores groups.
        if file.is_plugin_input() {
            return false;
        }
        match file.extraction_view() {
            ExtractionView::Object(object) => object.e_machine != bald_elf_types::EM_SPARCV9,
            // Its references are checked against the map below.
            ExtractionView::Dso(_) => true,
            ExtractionView::Summary { syms, meta, lazy, .. } => {
                lazy && syms.len() == meta.len()
                    && meta.first().is_none_or(|row| {
                        row.flags
                            & (GsymMeta::MEMBER_NAMES_HOLD_AT
                                | GsymMeta::PLUGIN_IR_SOURCE
                                | GsymMeta::NATIVE_PLUGIN_SUMMARY)
                            == 0
                    })
            }
        }
    })
}

/// With `BALD_INTERNAL_VERIFY_ONEPASS=1`, the membership and order of the last
/// selection, left for the engine to make instead.
static PLANNED: Mutex<Option<Selection>> = Mutex::new(None);

/// Compare the engine's selection with the last verified one-pass selection,
/// if any. Panics on a difference.
pub fn check_plan(plan: &Selection) {
    let Some(mut planned) = PLANNED.with(Option::take) else {
        return;
    };
    assert!(planned.live == plan.live, "one-pass extraction selected other members than the engine");
    assert_eq!(planned.order, plan.order, "one-pass member order differs from the engine");
    let mut positions = plan.load_at.clone();
    positions.sort_unstable();
    planned.load_at.sort_unstable();
    assert_eq!(planned.load_at, positions, "one-pass backward loads differ from the engine");
    let live = &plan.live;
    eprintln!("bald: verified one-pass extraction: {} inputs live", live.iter().filter(|&&live| live).count());
}

/// The parse pipeline a selection feeds: member slots and the per-object hook.
type Parse<'p, 'link> =
    (Option<&'p PreParsed<'link>>, Option<&'p (dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync)>);

/// The members lld loads, or None where the engine must decide (`simple`:
/// the caller asks for nothing the engine alone records).
pub fn select<'link, T: ExtractionInput<'link>>(
    par: &bald_par::Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    parse: Parse<'_, 'link>,
    simple: bool,
) -> Option<Selection> {
    // Links without archive members are the engine's at no cost.
    let lazy = |file: &T| matches!(file.extraction_view(), ExtractionView::Summary { lazy: true, .. });
    if !simple || !files.iter().any(lazy) {
        return None;
    }
    let selection = (if eligible(par, files, roots) { decide(par, storage, files, roots, parse) } else { None })?;
    if bald_env::verify_onepass() {
        PLANNED.with(|planned| *planned = Some(selection));
        return None;
    }
    Some(selection)
}

// The slot index serves as the name ID. Keep the low route bits in the
// index throughout probing, just as partitioning the old map did. Name
// equality within a partition uses the keyed confirmation and length.
const MAX_PARTITIONS: usize = 64;
const PROBES: usize = 128;
const SHARED: u32 = 1 << 31;

#[derive(Default)]
struct Slot {
    confirm: AtomicU64,
    length: AtomicU32,
    /// First archive provider. After insertion the top bit also records
    /// that a shared library defines the name.
    first: AtomicU32,
}

struct Names {
    slots: Vec<Slot>,
    mask: usize,
    stride: usize,
}

impl Names {
    fn new(par: &Par, count: usize) -> Option<Self> {
        // Bound both the allocation and the space for tagged indices.
        if count >= 1 << 27 {
            return None;
        }
        let size = (count + count / 4).next_power_of_two().max(PROBES);
        // Every partition must have room for a full probe sequence.
        let stride = MAX_PARTITIONS.min(size / PROBES);
        let slots = par.into_iter(0..size).map(|_| Slot::default()).collect();
        Some(Self { slots, mask: size - 1, stride })
    }

    #[inline]
    fn address(&self, hash: u64, confirm: u64) -> usize {
        (confirm as usize).wrapping_mul(self.stride) & self.mask | (hash as usize & (self.stride - 1))
    }

    #[inline]
    fn prefetch(&self, meta: &[GsymMeta], row: usize) {
        if let Some(next) = meta.get(row + PREFETCH) {
            bald_parallel_write::prefetch_read(&self.slots[self.address(next.h, next.c)]);
        }
    }

    /// During construction a failed insertion abandons the plan. Thus
    /// after construction a bounded probe always finds any inserted key.
    #[inline]
    fn probe<const INSERT: bool>(&self, hash: u64, confirm: u64, len: u32, file: u32) -> Option<u32> {
        if len == 0 || confirm == 0 {
            return None;
        }
        let mut index = self.address(hash, confirm);
        for _ in 0..PROBES {
            let slot = &self.slots[index];
            let mut observed = slot.confirm.load(Relaxed);
            if observed == 0 {
                if !INSERT {
                    return None;
                }
                match slot.confirm.compare_exchange(0, confirm, Relaxed, Relaxed) {
                    Err(value) => observed = value,
                    Ok(_) => {
                        // The nonzero length publishes both fields. No
                        // allocation or fallible work while holding a slot.
                        slot.first.store(file, Relaxed);
                        slot.length.store(len, Release);
                        return Some(index as u32);
                    }
                }
            }
            if confirm == observed {
                let mut length = slot.length.load(Acquire);
                while length == 0 {
                    std::hint::spin_loop();
                    length = slot.length.load(Acquire);
                }
                if length == len {
                    if INSERT && file < slot.first.load(Relaxed) {
                        slot.first.fetch_min(file, Relaxed);
                    }
                    return Some(index as u32);
                }
            }
            index = (index + self.stride) & self.mask;
        }
        None
    }

    #[inline]
    fn find(&self, m: &GsymMeta) -> Option<u32> {
        self.probe::<false>(m.h, m.c, m.len, 0)
    }

    fn lookup(&self, keys: &bald_input_name::NameHashKeys, name: &[u8]) -> Option<u32> {
        self.probe::<false>(
            bald_input_name::name_bytes_hash(name),
            bald_input_name::name_confirm(keys, name),
            u32::try_from(name.len()).ok()?,
            0,
        )
    }

    fn shared(&self, id: u32) -> bool {
        self.slots[id as usize].first.load(Relaxed) & SHARED != 0
    }
}

fn definition(syms: LazyRows<'_>, meta: &[GsymMeta], index: usize) -> bool {
    matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
}

#[derive(Default)]
struct Input {
    lazy: bool,
    definitions: Vec<u32>,
    // References in symbol order. A library may also define a name
    // between two references. Such definitions carry the high bit.
    references: Vec<u32>,
}
const DEFINE: u32 = 1 << 31;

impl Input {
    fn archive(&mut self, names: &Names, syms: LazyRows<'_>, meta: &[GsymMeta]) -> Option<()> {
        for (row, m) in meta.iter().enumerate() {
            names.prefetch(meta, row);
            let Some(kind @ (LazyKind::StrongUndef | LazyKind::WeakUndef)) = LazyKind::of(syms, meta, row) else {
                continue;
            };
            let local = m.flags & GsymMeta::LOCAL_REFERENCE != 0;
            if (kind == LazyKind::StrongUndef || local)
                && m.flags & GsymMeta::REGISTER_REFERENCE == 0
                && let Some(id) = names.find(m)
            {
                if local && names.shared(id) {
                    return None;
                }
                if kind == LazyKind::StrongUndef {
                    self.references.push(id);
                }
            }
        }
        Some(())
    }

    fn object(&mut self, names: &Names, keys: &bald_input_name::NameHashKeys, obj: &ObjectFile<'_>) -> Option<()> {
        if obj.versioned_globals {
            self.definitions.extend(obj.default_version_definitions().filter_map(|(name, _)| names.lookup(keys, name)));
        }
        let syms = &obj.symbols[obj.first_global.min(obj.symbols.len())..];
        let meta = obj.gsym_meta_all();
        for (row, (m, sym)) in meta.iter().zip(syms).enumerate() {
            names.prefetch(meta, row);
            let Some(id) = names.find(m) else {
                continue;
            };
            if sym.is_common() {
                return None;
            }
            if sym.is_undef() {
                if sym.st_other & 3 != 0 && names.shared(id) {
                    return None;
                }
                if sym.binding() != bald_elf_types::STB_WEAK {
                    self.references.push(id);
                }
            } else {
                self.definitions.push(id);
            }
        }
        Some(())
    }

    fn library<'link, T: ExtractionInput<'link>>(
        &mut self,
        names: &Names,
        keys: &bald_input_name::NameHashKeys,
        dso: &bald_dynamic::SharedObject<'link>,
        files: &[T],
        index: usize,
    ) -> Option<()> {
        let mut ordered = Vec::new();
        for r in &dso.refs {
            if r.kind == DsoRefKind::Needed || r.name.contains(&b'@') {
                continue;
            }
            let Some(id) = names.lookup(keys, r.name) else {
                continue;
            };
            let provider = (names.slots[id as usize].first.load(Relaxed) & !SHARED) as usize;
            if r.kind != DsoRefKind::Strong || provider >= index || files[provider].rank() > files[index].rank() {
                return None;
            }
            ordered.push((r.symbol_index, id));
        }
        // A member pulled in by this library can refer to a name the
        // library defines later. Only earlier definitions can satisfy it.
        if !ordered.is_empty() && !self.definitions.is_empty() {
            self.definitions.clear();
            for (name, symbol) in dso.defs.iter_serial() {
                if let Some(id) = names.lookup(keys, name) {
                    ordered.push((dso.definition_index(symbol), id | DEFINE));
                }
            }
        }
        ordered.sort_by_key(|r| r.0);
        self.references.extend(ordered.into_iter().map(|(_, id)| id));
        Some(())
    }
}

// State per name. Zero is unseen, a provider is its input index plus
// one, WAITING is an unsatisfied strong reference and BOUND is final.
const BOUND: u32 = u32::MAX - 1;
const WAITING: u32 = u32::MAX;

fn prepare<'link, T: ExtractionInput<'link>>(
    par: &Par,
    keys: &bald_input_name::NameHashKeys,
    files: &[T],
    roots: &Roots<'_>,
) -> Option<(Vec<Input>, Vec<u32>)> {
    if files.len() >= SHARED as usize {
        return None;
    }
    let count = par
        .iter(files)
        .map(|file| {
            let ExtractionView::Summary { syms, meta, .. } = file.extraction_view() else {
                return 0;
            };
            (0..meta.len()).filter(|&j| definition(syms, meta, j)).count()
        })
        .sum();
    let names = Names::new(par, count)?;
    let mut inputs: Vec<Input> = par
        .iter(files)
        .enumerate()
        .map(|(index, file)| {
            let ExtractionView::Summary { syms, meta, .. } = file.extraction_view() else {
                return Some(Input::default());
            };
            let mut definitions = Vec::with_capacity(meta.len() / 2 + 1);
            for (row, m) in meta.iter().enumerate() {
                names.prefetch(meta, row);
                if m.len != 0 && definition(syms, meta, row) {
                    definitions.push(names.probe::<true>(m.h, m.c, m.len, index as u32)?);
                }
            }
            Some(Input { lazy: true, definitions, references: Vec::new() })
        })
        .collect::<Option<_>>()?;

    // Check library definitions before classifying hidden references.
    // The general engine distinguishes regular and shared bindings.
    for (input, file) in inputs.iter_mut().zip(files) {
        if let ExtractionView::Dso(dso) = file.extraction_view() {
            for name in dso.defs.keys() {
                if let Some(id) = names.lookup(keys, name) {
                    names.slots[id as usize].first.fetch_or(SHARED, Relaxed);
                    input.definitions.push(id);
                }
            }
        }
    }
    par.iter_mut(&mut inputs).enumerate().try_for_each(|(index, input)| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, .. } => input.archive(&names, syms, meta),
        ExtractionView::Object(obj) => input.object(&names, keys, obj),
        ExtractionView::Dso(dso) => input.library(&names, keys, dso, files, index),
    })?;

    // -u is in force before the first file. LLD requests the entry
    // point after the last file, so an input may have defined it by then.
    let forced: FxHashSet<&[u8]> = roots.forced.iter().map(|n| n.as_bytes()).collect();
    let mut state = vec![0u32; names.slots.len()];
    let mut last = Input::default();
    for name in roots.undefined {
        if let Some(id) = names.lookup(keys, name.as_bytes()) {
            if forced.contains(name.as_bytes()) {
                state[id as usize] = WAITING;
            } else {
                last.references.push(id);
            }
        }
    }
    inputs.push(last);
    Some((inputs, state))
}

#[inline]
fn offer(state: &mut [u32], definitions: &[u32], index: usize) -> bool {
    for (row, &id) in definitions.iter().enumerate() {
        if let Some(&next) = definitions.get(row + PREFETCH) {
            bald_parallel_write::prefetch_read(&state[next as usize]);
        }
        let entry = &mut state[id as usize];
        if *entry == WAITING {
            return true;
        }
        if *entry == 0 {
            *entry = 1 + index as u32;
        }
    }
    false
}

#[inline]
fn define(state: &mut [u32], definitions: &[u32]) {
    for (row, &id) in definitions.iter().enumerate() {
        if let Some(&next) = definitions.get(row + PREFETCH) {
            bald_parallel_write::prefetch_read(&state[next as usize]);
        }
        state[id as usize] = BOUND;
    }
}

/// Follow references up to and including the next backward load.
/// Save only the unvisited suffix when the caller must resume later.
#[inline]
fn next_member(state: &mut [u32], stack: &mut Vec<&[u32]>) -> Option<usize> {
    while let Some(mut rows) = stack.pop() {
        while let Some((&encoded, tail)) = rows.split_first() {
            rows = tail;
            if let Some(&next) = rows.get(PREFETCH) {
                bald_parallel_write::prefetch_read(&state[(next & !DEFINE) as usize]);
            }
            let entry = &mut state[(encoded & !DEFINE) as usize];
            if encoded & DEFINE != 0 {
                *entry = BOUND;
                continue;
            }
            match *entry {
                WAITING | BOUND => {}
                0 => *entry = WAITING,
                provider => {
                    if !rows.is_empty() {
                        stack.push(rows);
                    }
                    return Some(provider as usize - 1);
                }
            }
        }
    }
    None
}

fn walk<'link, T: ExtractionInput<'link>>(
    files: &[T],
    inputs: &[Input],
    state: &mut [u32],
    mut schedule: impl FnMut(usize),
) -> Selection {
    let mut scan = bald_resolve_scan_order::ScanOrder::new(files);
    scan.choose_as_lld();
    let mut selection = Selection::eager(bald_resolve_extract_types::eager_inputs(files));
    let mut stack = Vec::new();
    for (at, input) in inputs.iter().enumerate() {
        let mut next = if input.lazy {
            if !offer(state, &input.definitions, at) {
                continue;
            }
            Some(at)
        } else {
            define(state, &input.definitions);
            stack.push(input.references.as_slice());
            next_member(state, &mut stack)
        };
        while let Some(index) = next {
            // The input defines every name for which it can be a
            // provider. Binding them before following any references
            // also terminates cycles without a visited-set traversal.
            debug_assert!(!selection.live[index]);
            selection.live[index] = true;
            selection.order.push(index);
            let read = if at == files.len() { at } else { scan.archive_start(at) };
            if read > scan.archive_start(index) {
                selection.load_at.push((index, read));
            }
            schedule(index);
            let loaded = &inputs[index];
            define(state, &loaded.definitions);
            stack.push(loaded.references.as_slice());
            next = next_member(state, &mut stack);
        }
    }
    selection
}

fn decide<'link, T: ExtractionInput<'link>>(
    par: &Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<Selection> {
    let (inputs, mut state) = prepare(par, storage.name_hash().keys(), files, roots)?;
    let Some(parsed) = pre else {
        return Some(walk(files, &inputs, &mut state, |_| {}));
    };
    let archive_bytes = files.iter().fold(0usize, |total, file| {
        total.saturating_add(match file.extraction_view() {
            ExtractionView::Summary { lazy: true, data, .. } => data.len(),
            ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => 0,
        })
    });
    let parse_member = |par: &bald_par::Par, index: usize| {
        let ExtractionView::Summary { name, data, meta, .. } = files[index].extraction_view() else {
            return;
        };
        if !bald_performance_policy::extraction::PRODUCTION.spawn_parsed_member(archive_bytes, data.len()) {
            return;
        }
        parsed.remember_globals(index, meta);
        let origin = (files[index].archive_name_len(), files[index].rank());
        if let Some(object) = parsed.fill(par, storage, index, name, data, origin)
            && let Some(analyze) = on_parsed
        {
            analyze(par, index, object);
        }
    };
    let parse_member = &parse_member;
    Some(par.scope(|_, scope| {
        let mut batch = [0; PARSE_RUN];
        let mut used = 0;
        let selection = walk(files, &inputs, &mut state, |index| {
            batch[used] = index;
            used += 1;
            if used == PARSE_RUN {
                let todo = batch;
                scope.spawn(move |par, _| {
                    for index in todo {
                        parse_member(par, index);
                    }
                });
                used = 0;
            }
        });
        for &index in &batch[..used] {
            scope.spawn(move |par, _| parse_member(par, index));
        }
        selection
    }))
}
