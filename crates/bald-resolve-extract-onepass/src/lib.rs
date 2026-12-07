//! LLD's archive member selection from one map of archive definitions.
//!
//! The ordinary engine builds an archive name table, resolves every lazy
//! member's rows against it and drains or plans extraction from those
//! rows. Here, the archive members' definitions go into one map in a single
//! parallel pass over their summaries, and selection is a relaxation over
//! references read only in members that load.
//!
//! The model is the order-free planner's (`bald-resolve-extract-unordered`):
//! lld takes up a reference made at time `at` (an input position) once it
//! has read the name's first provider, at `max(provider, at)`, and loads the
//! provider then unless the name is defined by that point. A member's time
//! is that of its earliest such reference. An object's definition at
//! position `i` defines the name from `i` on; a shared library's does the
//! same for references with default visibility. Where this cannot prove it
//! matches lld (two definers of one name loading at the same time), or the
//! link uses anything else (scripts, LTO, --wrap, versioned archive names,
//! shared-library references, COMMON upgrades), it returns `None` and the
//! engine decides as before.

use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazyKind, LazySym, ObjectFile};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots, Selection};
use rayon::prelude::*;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

/// Name-map shards, by the name's route hash.
const BUCKETS: usize = 64;
/// Inputs per summary-reading task.
const GROUP: usize = 64;
const NONE: u32 = u32::MAX;

/// One archive-defined name.
struct Entry {
    confirm: u64,
    len: u32,
    /// The first member defining it, by input position: lld's provider.
    first: u32,
    /// The earliest object (regular) and shared-library definitions.
    object: AtomicU32,
    shared: AtomicU32,
    /// Index of its definers in the bucket's list when several members
    /// define it, else `NONE`.
    definers: u32,
}

struct Bucket {
    table: hashbrown::HashTable<Entry>,
    definers: Vec<Vec<u32>>,
}

/// A name as the map finds it: bucket and entry.
#[derive(Clone, Copy)]
struct Name<'m> {
    entry: &'m Entry,
    definers: &'m [u32],
}

struct Map {
    buckets: Vec<Bucket>,
}

impl Map {
    #[inline]
    fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<Name<'_>> {
        let bucket = &self.buckets[hash as usize % BUCKETS];
        let entry = bucket.table.find(confirm, |e| e.confirm == confirm && e.len as usize == len)?;
        let definers = if entry.definers == NONE { &[][..] } else { &bucket.definers[entry.definers as usize] };
        Some(Name { entry, definers })
    }
}

/// A reference lld takes up at `at`.
#[derive(Clone, Copy)]
struct Reference<'m> {
    name: Name<'m>,
    at: u32,
    local: bool,
}

/// Whether `r` is still unmet when lld takes it up; None when two definers
/// of its name load at that very time, so only lld's order decides.
#[inline]
fn unmet(time: &[AtomicU32], r: Reference<'_>) -> Option<bool> {
    let entry = r.name.entry;
    if entry.object.load(Relaxed) <= r.at || (!r.local && entry.shared.load(Relaxed) <= r.at) {
        return Some(false);
    }
    if r.name.definers.is_empty() {
        return Some(time[entry.first as usize].load(Relaxed) >= r.at);
    }
    let (mut earlier, mut tied) = (false, false);
    for &member in r.name.definers {
        let at = time[member as usize].load(Relaxed);
        earlier |= at < r.at;
        tied |= member != entry.first && at == r.at;
    }
    if earlier {
        Some(false)
    } else if tied {
        None
    } else {
        Some(true)
    }
}

/// Whether this link's extraction is one the map decides.
fn eligible<'link, T: ExtractionInput<'link>>(files: &[T], roots: &Roots<'_>) -> bool {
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
    files.par_iter().all(|file| {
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

/// With `BALD_INTERNAL_VERIFY_ONEPASS=1`, the live inputs of the last
/// selection, left for the engine to make instead.
static PLANNED: std::sync::Mutex<Option<Vec<bool>>> = std::sync::Mutex::new(None);

/// Compare the engine's selection with the last verified one-pass selection,
/// if any. Panics on a difference.
pub fn check_plan(live: &[bool]) {
    let Some(planned) = PLANNED.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take() else {
        return;
    };
    assert!(planned == live, "one-pass extraction selected other members than the engine");
    eprintln!("bald: verified one-pass extraction: {} inputs live", live.iter().filter(|&&live| live).count());
}

/// The parse pipeline a selection feeds: member slots and the per-object hook.
type Parse<'p, 'link> = (Option<&'p PreParsed<'link>>, Option<&'p (dyn Fn(usize, &'link ObjectFile<'link>) + Sync)>);

/// A member's strong references, resolved to names once.
type MemberRefs<'m> = OnceLock<Box<[(Name<'m>, bool)]>>;

/// The members lld loads, or None where the engine must decide (`simple`:
/// the caller asks for nothing the engine alone records).
pub fn select<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    parse: Parse<'_, 'link>,
    simple: bool,
) -> Option<Selection> {
    if !simple || !eligible(files, roots) {
        return None;
    }
    let selection = decide(storage, files, roots, parse)?;
    if bald_env::verify_onepass() {
        *PLANNED.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(selection.live);
        return None;
    }
    Some(selection)
}

#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<Selection> {
    let keys = storage.name_hash().keys();
    let end = files.len();
    let member = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms, meta)),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let definition = |syms: &[LazySym<'_>], meta: &[GsymMeta], index: usize| {
        matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
    };

    // One pass over the members' summaries: each definition into its
    // bucket's list, grouped by input so the map is built in input order.
    let groups: Vec<Vec<Vec<(u64, u32, u32)>>> = (0..end.div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut buckets: Vec<Vec<(u64, u32, u32)>> = (0..BUCKETS).map(|_| Vec::new()).collect();
            for index in group * GROUP..((group + 1) * GROUP).min(end) {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        buckets[m.h as usize % BUCKETS].push((m.c, m.len, index as u32));
                    }
                }
            }
            buckets
        })
        .collect();
    let map = Map {
        buckets: (0..BUCKETS)
            .into_par_iter()
            .map(|bucket| {
                let count: usize = groups.iter().map(|group| group[bucket].len()).sum();
                let mut table: hashbrown::HashTable<Entry> = hashbrown::HashTable::with_capacity(count);
                let mut definers: Vec<Vec<u32>> = Vec::new();
                for group in &groups {
                    for &(confirm, len, file) in &group[bucket] {
                        let entry = table
                            .entry(confirm, |e| e.confirm == confirm && e.len == len, |e| e.confirm)
                            .or_insert(Entry {
                                confirm,
                                len,
                                first: file,
                                object: AtomicU32::new(NONE),
                                shared: AtomicU32::new(NONE),
                                definers: NONE,
                            })
                            .into_mut();
                        if entry.first != file {
                            if entry.definers == NONE {
                                entry.definers = definers.len() as u32;
                                definers.push(vec![entry.first]);
                            }
                            let list = &mut definers[entry.definers as usize];
                            if list.last() != Some(&file) {
                                list.push(file);
                            }
                        }
                    }
                }
                Bucket { table, definers }
            })
            .collect(),
    };
    drop(groups);

    // Objects' and shared libraries' definitions of archive names, and the
    // objects' references to them (the roots, made when the object is read).
    let blocked = AtomicBool::new(false);
    let object_roots: Vec<Vec<Reference<'_>>> = (0..end)
        .into_par_iter()
        .map(|index| {
            let mut found = Vec::new();
            match files[index].extraction_view() {
                ExtractionView::Object(object) => {
                    let globals = &object.symbols[object.first_global.min(object.symbols.len())..];
                    for (symbol, m) in globals.iter().zip(object.gsym_meta_all()) {
                        if m.len == 0 {
                            continue;
                        }
                        let Some(name) = map.find(m.h, m.c, m.len as usize) else { continue };
                        if symbol.is_common() {
                            // A COMMON may be upgraded by an archive's
                            // definition: the engine's business.
                            blocked.store(true, Relaxed);
                        } else if !symbol.is_undef() {
                            name.entry.object.fetch_min(index as u32, Relaxed);
                        } else if symbol.binding() != bald_elf_types::STB_WEAK {
                            let at = name.entry.first.max(index as u32);
                            found.push(Reference { name, at, local: symbol.st_other & 3 != 0 });
                        }
                    }
                }
                ExtractionView::Dso(dso) => {
                    // A shared library's reference to an archive name binds
                    // by lld's order: the engine's business.
                    let archived = |name: &[u8]| {
                        map.find(
                            bald_input_name::name_bytes_hash(name),
                            bald_input_name::name_confirm(keys, name),
                            name.len(),
                        )
                        .is_some()
                    };
                    // As the engine seeds them: lld records strong and weak
                    // references by their exact (qualified) spelling.
                    if dso.refs.iter().any(|reference| {
                        matches!(reference.kind, bald_dynamic::DsoRefKind::Strong | bald_dynamic::DsoRefKind::Weak)
                            && archived(reference.name)
                    }) {
                        blocked.store(true, Relaxed);
                    }
                    for name in dso.defs.keys() {
                        let hash = bald_input_name::name_bytes_hash(name);
                        let confirm = bald_input_name::name_confirm(keys, name);
                        if let Some(found) = map.find(hash, confirm, name.len()) {
                            found.entry.shared.fetch_min(index as u32, Relaxed);
                        }
                    }
                }
                ExtractionView::Summary { .. } => {}
            }
            found
        })
        .collect();
    if blocked.load(Relaxed) {
        return None;
    }
    let mut roots_list: Vec<Reference<'_>> = object_roots.into_iter().flatten().collect();
    // Command-line roots (-u, the entry): forced ones at the start, the rest
    // after the last input.
    for name in roots.undefined {
        let bytes = name.as_bytes();
        let Some(found) =
            map.find(bald_input_name::name_bytes_hash(bytes), bald_input_name::name_confirm(keys, bytes), bytes.len())
        else {
            continue;
        };
        let early = roots.forced.iter().any(|forced| forced.as_bytes() == bytes);
        let referrer = if early { 0 } else { end as u32 };
        roots_list.push(Reference { name: found, at: found.entry.first.max(referrer), local: false });
    }

    // Each member's strong references, resolved once.
    let member_refs: Vec<MemberRefs<'_>> = (0..end).map(|_| OnceLock::new()).collect();
    let refs_of = |index: usize| -> &[(Name<'_>, bool)] {
        member_refs[index].get_or_init(|| {
            let Some((syms, meta)) = member(index) else { return Box::default() };
            (0..syms.len())
                .filter_map(|row| {
                    let m = &meta[row];
                    if LazyKind::of(syms, meta, row) != Some(LazyKind::StrongUndef)
                        || m.flags & GsymMeta::REGISTER_REFERENCE != 0
                        || m.len == 0
                    {
                        return None;
                    }
                    let name = map.find(m.h, m.c, m.len as usize)?;
                    Some((name, m.flags & GsymMeta::LOCAL_REFERENCE != 0))
                })
                .collect()
        })
    };
    let time: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
    let propose = |r: Reference<'_>| -> Option<usize> {
        match unmet(&time, r) {
            Some(true) | None => {
                let provider = r.name.entry.first as usize;
                (time[provider].fetch_min(r.at, Relaxed) > r.at).then_some(provider)
            }
            Some(false) => None,
        }
    };
    let mut frontier: Vec<usize> = roots_list.par_iter().filter_map(|&r| propose(r)).collect();
    while !frontier.is_empty() {
        frontier.sort_unstable();
        frontier.dedup();
        frontier = frontier
            .par_iter()
            .flat_map_iter(|&index| {
                let at = time[index].load(Relaxed);
                let mut next = Vec::new();
                for &(name, local) in refs_of(index) {
                    next.extend(propose(Reference { name, at: name.entry.first.max(at), local }));
                }
                next
            })
            .collect();
    }

    // Fixpoint: every loaded member's time is its earliest valid reference,
    // and no valid reference leaves its provider unloaded.
    let best: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
    let consistent = AtomicBool::new(true);
    let ties = std::sync::Mutex::new(Vec::new());
    let check = |r: Reference<'_>| match unmet(&time, r) {
        Some(true) => {
            let provider = r.name.entry.first as usize;
            if time[provider].load(Relaxed) == NONE {
                consistent.store(false, Relaxed);
            }
            best[provider].fetch_min(r.at, Relaxed);
        }
        Some(false) => {}
        None => {
            ties.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((r.name.entry.first as usize, r.at))
        }
    };
    roots_list.par_iter().for_each(|&r| check(r));
    let loaded: Vec<usize> = (0..end).into_par_iter().filter(|&index| time[index].load(Relaxed) != NONE).collect();
    loaded.par_iter().for_each(|&index| {
        let at = time[index].load(Relaxed);
        for &(name, local) in refs_of(index) {
            check(Reference { name, at: name.entry.first.max(at), local });
        }
    });
    let fixed = loaded.par_iter().all(|&index| best[index].load(Relaxed) == time[index].load(Relaxed));
    let decided = ties.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner).iter().all(|&(provider, at)| {
        let loaded = time[provider].load(Relaxed);
        loaded < at || (loaded == at && best[provider].load(Relaxed) == at)
    });
    if !consistent.load(Relaxed) || !fixed || !decided {
        return None;
    }

    // The selection, as the engine reports an order-free plan's.
    let mut order = bald_resolve_scan_order::ScanOrder::new(files);
    order.choose_as_lld();
    let mut live = bald_resolve_extract_types::eager_inputs(files);
    let mut by_time: Vec<(u32, usize)> = loaded.iter().map(|&index| (time[index].load(Relaxed), index)).collect();
    by_time.par_sort_unstable();
    let mut load_at = Vec::new();
    for &(at, index) in &by_time {
        live[index] = true;
        let at = at as usize;
        let read = if at < end { order.archive_start(at) } else { at };
        if read > order.archive_start(index) {
            load_at.push((index, read));
        }
    }
    if let Some(parsed) = pre {
        let archive_bytes = files.iter().fold(0usize, |total, file| {
            total.saturating_add(match file.extraction_view() {
                ExtractionView::Summary { lazy: true, data, .. } => data.len(),
                ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => 0,
            })
        });
        by_time.par_iter().for_each(|&(_, index)| {
            let ExtractionView::Summary { name, data, .. } = files[index].extraction_view() else { return };
            if !bald_performance_policy::extraction::PRODUCTION.spawn_parsed_member(archive_bytes, data.len()) {
                return;
            }
            if let Some((_, meta)) = member(index) {
                parsed.remember_globals(index, meta);
            }
            let origin = (files[index].archive_name_len(), files[index].rank());
            if let Some(object) = parsed.fill(storage, index, name, data, origin)
                && let Some(analyze) = on_parsed
            {
                analyze(index, object);
            }
        });
    }
    Some(Selection {
        live,
        order: by_time.into_iter().map(|(_, index)| index).collect(),
        load_order: None,
        load_at,
        script_undefined: None,
        script_provided: None,
        script_definitions: Vec::new(),
    })
}
