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
//! shared-library references, COMMON upgrades, hidden references to names a
//! shared library defines), it returns `None` and the
//! engine decides as before.

use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazyKind, LazyRows, ObjectFile};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots, Selection};
use bald_resolve_occ::RowKind;
use rayon::prelude::*;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

const NONE: u32 = bald_resolve_link_names::NONE;

/// One archive-defined name's record (`bald_resolve_link_names`).
type Entry = bald_resolve_link_names::Name;
type Map<'link> = bald_resolve_link_names::LinkNames<'link>;

/// A name as selection reads it: its record and its archive definers
/// after the first.
#[derive(Clone, Copy)]
struct Name<'m> {
    entry: &'m Entry,
    definers: &'m [u32],
}

fn name_in<'m>(map: &'m Map<'_>, entry: &'m Entry) -> Name<'m> {
    Name { entry, definers: map.definers(entry) }
}

/// A member's strong reference, resolved once: its entry's address with
/// the reference's locality in the low bit (entries are 8-byte aligned).
#[derive(Clone, Copy)]
struct Ref(usize);

impl Ref {
    fn new(entry: &Entry, local: bool) -> Self {
        Self(std::ptr::from_ref(entry) as usize | usize::from(local))
    }

    /// The name and locality, from `map`, which holds the entry.
    #[inline]
    fn get<'m>(self, map: &'m Map<'_>) -> (Name<'m>, bool) {
        // SAFETY: built by `new` from an entry `map` holds, which lives as
        // long as `map`; the low bit is the flag, not part of the address.
        let entry = unsafe { &*((self.0 & !1) as *const Entry) };
        (name_in(map, entry), self.0 & 1 != 0)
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
type MemberRefs = OnceLock<Box<[Ref]>>;

/// The members lld loads, or None where the engine must decide (`simple`:
/// the caller asks for nothing the engine alone records).
pub fn select<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    parse: Parse<'_, 'link>,
    simple: bool,
) -> Option<Selection> {
    // Links without archive members are the engine's at no cost.
    let lazy = |file: &T| matches!(file.extraction_view(), ExtractionView::Summary { lazy: true, .. });
    if !simple || !files.iter().any(lazy) || !eligible(files, roots) {
        return None;
    }
    let (selection, map) = decide(storage, files, roots, parse)?;
    if bald_env::verify_onepass() {
        *PLANNED.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(selection.live);
        return None;
    }
    // Resolution numbers names by this table's keys and adopts the inputs'
    // occurrences it built, instead of sorting and hashing them again.
    bald_resolve_name_keys::publish_key_table(storage, map);
    let inputs: Vec<(usize, bald_resolve_occ::FileOccurrences<'link>)> = (files.iter().zip(&map.per_file))
        .zip(&selection.live)
        .filter(|&(_, &live)| live)
        .filter_map(|((file, &occurrences), _)| {
            let metadata = match file.extraction_view() {
                ExtractionView::Summary { meta, lazy: true, .. } => meta,
                ExtractionView::Object(object) => object.gsym_meta_all(),
                ExtractionView::Summary { .. } | ExtractionView::Dso(_) => return None,
            };
            Some((metadata.as_ptr() as usize, occurrences))
        })
        .collect();
    bald_resolve_name_keys::publish_occurrences(storage, &inputs);
    Some(selection)
}

#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<(Selection, &'link Map<'link>)> {
    let keys = storage.name_hash().keys();
    let end = files.len();
    let member = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms, meta)),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let definition = |syms: LazyRows<'_>, meta: &[GsymMeta], index: usize| {
        matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
    };
    // A shared library's reference to an archive name binds by lld's order:
    // the engine's business. Archive names hold no `@` here, so only plain
    // references can name one: those are checked as definitions are read.
    let mut dso_refs: hashbrown::HashSet<(u64, usize)> = hashbrown::HashSet::new();
    let mut dso_bits = vec![0u64; 1 << 10];
    for file in files {
        let ExtractionView::Dso(dso) = file.extraction_view() else { continue };
        for reference in &dso.refs {
            let name = reference.name;
            if !matches!(reference.kind, bald_dynamic::DsoRefKind::Strong | bald_dynamic::DsoRefKind::Weak)
                || name.contains(&b'@')
            {
                continue;
            }
            let hash = bald_input_name::name_bytes_hash(name);
            dso_bits[(hash as usize >> 6) & 1023] |= 1 << (hash & 63);
            dso_refs.insert((bald_input_name::name_confirm(keys, name), name.len()));
        }
    }
    let referenced_by_dso = |m: &GsymMeta| {
        dso_bits[(m.h as usize >> 6) & 1023] & (1 << (m.h & 63)) != 0 && dso_refs.contains(&(m.c, m.len as usize))
    };
    let blocked = AtomicBool::new(false);
    // Checked before anything is numbered: a declined link pays only this.
    let dso_referenced = |index: usize| {
        member(index).is_some_and(|(syms, meta)| {
            (meta.iter().enumerate()).any(|(row, m)| m.len != 0 && definition(syms, meta, row) && referenced_by_dso(m))
        })
    };
    if !dso_refs.is_empty() && (0..end).into_par_iter().any(dso_referenced) {
        return None;
    }

    // Every input's global rows, numbered once per shard in input order:
    // the names' records say who defines and who refers to each.
    let rows: Vec<bald_resolve_link_names::Rows<'_>> = files
        .iter()
        .map(|file| match file.extraction_view() {
            ExtractionView::Summary { meta, lazy: true, .. } => bald_resolve_link_names::Rows::Member(meta),
            ExtractionView::Object(object) => bald_resolve_link_names::Rows::Object(object.gsym_meta_all()),
            ExtractionView::Summary { .. } | ExtractionView::Dso(_) => bald_resolve_link_names::Rows::None,
        })
        .collect();
    let kind = |index: usize, row: usize| -> RowKind {
        match files[index].extraction_view() {
            ExtractionView::Summary { syms, meta, .. } => {
                let m = &meta[row];
                if definition(syms, meta, row) {
                    RowKind::Definition
                } else if LazyKind::of(syms, meta, row) == Some(LazyKind::StrongUndef)
                    && m.flags & GsymMeta::REGISTER_REFERENCE == 0
                    && m.len != 0
                {
                    if m.flags & GsymMeta::LOCAL_REFERENCE != 0 { RowKind::HiddenReference } else { RowKind::Reference }
                } else {
                    RowKind::Other
                }
            }
            ExtractionView::Object(object) => {
                let symbol = &object.symbols[object.first_global + row];
                let hidden = symbol.st_other & 3 != 0;
                if symbol.is_common() {
                    RowKind::Common
                } else if !symbol.is_undef() {
                    RowKind::Definition
                } else if symbol.binding() == bald_elf_types::STB_WEAK {
                    if hidden { RowKind::HiddenWeakReference } else { RowKind::Other }
                } else if hidden {
                    RowKind::HiddenReference
                } else {
                    RowKind::Reference
                }
            }
            ExtractionView::Dso(_) => RowKind::Other,
        }
    };
    // Retained for the link: resolution adopts its numbering.
    let built = bald_resolve_link_names::build(storage, &rows, &kind);
    // SAFETY: metadata teardown drops owned containers without reading borrowed input.
    let map: &'link Map<'link> = unsafe { storage.retain_borrowed(built) };
    drop(rows);
    if blocked.load(Relaxed) {
        return None;
    }

    // The objects' references to archive names (the roots, made when the
    // object is read), and shared libraries' definitions of them.
    let object_roots: Vec<Vec<Reference<'_>>> = (0..end)
        .into_par_iter()
        .map(|index| {
            let mut found = Vec::new();
            match files[index].extraction_view() {
                ExtractionView::Object(_) => {
                    let (occs, offsets) = map.per_file[index];
                    for shard in 0..bald_input_types::NAME_SHARDS {
                        for occ in &occs[offsets[shard] as usize..offsets[shard + 1] as usize] {
                            let entry = map.name_of(shard, occ);
                            if !entry.archived() {
                                continue;
                            }
                            let local = match occ.kind() {
                                // A COMMON may be upgraded by an archive's
                                // definition: the engine's business.
                                RowKind::Common => {
                                    blocked.store(true, Relaxed);
                                    continue;
                                }
                                RowKind::Reference => false,
                                RowKind::HiddenReference => true,
                                RowKind::Definition | RowKind::Other | RowKind::HiddenWeakReference => continue,
                            };
                            found.push(Reference {
                                name: name_in(&map, entry),
                                at: entry.first.max(index as u32),
                                local,
                            });
                        }
                    }
                }
                ExtractionView::Dso(dso) => {
                    for defined in dso.defs.keys() {
                        let hash = bald_input_name::name_bytes_hash(defined);
                        let confirm = bald_input_name::name_confirm(keys, defined);
                        if let Some(entry) = map.find(hash, confirm, defined.len()).filter(|entry| entry.archived()) {
                            // A shared definition displaces a lazy symbol, and a
                            // hidden or protected reference then leaves the name
                            // undefined without making the member lazy again
                            // (LLD's Symbol::resolve): the engine's business.
                            if entry.hidden() {
                                blocked.store(true, Relaxed);
                            }
                            entry.shared.fetch_min(index as u32, Relaxed);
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
        if !found.archived() {
            continue;
        }
        let early = roots.forced.iter().any(|forced| forced.as_bytes() == bytes);
        let referrer = if early { 0 } else { end as u32 };
        roots_list.push(Reference { name: name_in(&map, found), at: found.first.max(referrer), local: false });
    }

    // Each member's strong references, resolved once.
    let member_refs: Vec<MemberRefs> = (0..end).map(|_| OnceLock::new()).collect();
    let refs_of = |index: usize| -> &[Ref] {
        member_refs[index].get_or_init(|| {
            if member(index).is_none() {
                return Box::default();
            }
            let (occs, offsets) = map.per_file[index];
            (0..bald_input_types::NAME_SHARDS)
                .flat_map(|shard| {
                    occs[offsets[shard] as usize..offsets[shard + 1] as usize].iter().map(move |occ| (shard, occ))
                })
                .filter_map(|(shard, occ)| {
                    let local = match occ.kind() {
                        RowKind::Reference => false,
                        RowKind::HiddenReference => true,
                        _ => return None,
                    };
                    let entry = map.name_of(shard, occ);
                    entry.archived().then(|| Ref::new(entry, local))
                })
                .collect()
        })
    };
    // A member's parse starts once it is first proposed: times only fall,
    // so a proposed member stays loaded (and should the plan be refused, the
    // engine reads the same slot).
    let archive_bytes = files.iter().fold(0usize, |total, file| {
        total.saturating_add(match file.extraction_view() {
            ExtractionView::Summary { lazy: true, data, .. } => data.len(),
            ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => 0,
        })
    });
    let started: Vec<AtomicBool> = (0..if pre.is_some() { end } else { 0 }).map(|_| AtomicBool::new(false)).collect();
    let parse_member = |index: usize| {
        let (Some(parsed), ExtractionView::Summary { name, data, .. }) = (pre, files[index].extraction_view()) else {
            return;
        };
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
    };
    let parse_member = &parse_member;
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
    let planned = rayon::scope(|scope| {
        let mut frontier: Vec<usize> = roots_list.par_iter().filter_map(|&r| propose(r)).collect();
        while !frontier.is_empty() {
            frontier.sort_unstable();
            frontier.dedup();
            for &index in &frontier {
                if started.get(index).is_some_and(|started| !started.swap(true, Relaxed)) {
                    scope.spawn(move |_| parse_member(index));
                }
            }
            frontier = frontier
                .par_iter()
                .flat_map_iter(|&index| {
                    let at = time[index].load(Relaxed);
                    let mut next = Vec::new();
                    for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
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
            // A member's hidden reference to a name a shared library defines
            // (see above).
            _ if r.local && r.name.entry.shared.load(Relaxed) != NONE => consistent.store(false, Relaxed),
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
            for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
                check(Reference { name, at: name.entry.first.max(at), local });
            }
        });
        let fixed = loaded.par_iter().all(|&index| best[index].load(Relaxed) == time[index].load(Relaxed));
        let decided =
            ties.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner).iter().all(|&(provider, at)| {
                let loaded = time[provider].load(Relaxed);
                loaded < at || (loaded == at && best[provider].load(Relaxed) == at)
            });
        (consistent.load(Relaxed) && fixed && decided).then_some(loaded)
    });
    let loaded = planned?;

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
    Some((
        Selection {
        live,
        order: by_time.into_iter().map(|(_, index)| index).collect(),
        load_order: None,
        load_at,
        script_undefined: None,
        script_provided: None,
        script_definitions: Vec::new(),
        },
        map,
    ))
}
