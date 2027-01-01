#![forbid(unsafe_code)]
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
//! matches lld (two definers of one name loading at the same time, or members
//! that only need each other), or the
//! link uses anything else (scripts, LTO, --wrap, versioned archive names,
//! weak or forward library references, COMMON upgrades, hidden references
//! to names a shared library defines), it returns `None` and the ordinary
//! engine decides.

use bald_dynamic::DsoRefKind;
use bald_input_materialize::PreParsed;
use bald_input_types::{GsymMeta, LazyKind, LazyRows, ObjectFile};
use bald_par::{Mutex, Once, Par, ParIteratorExt};
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, Roots, Selection};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

/// Name-map shards, by the name's route hash.
const BUCKETS: usize = 64;
/// Inputs per summary-reading task.
const GROUP: usize = 64;
/// Members parsed in turn by one task.
const PARSE_RUN: usize = 4;

/// Marks the input of a weak definition in [`GroupDefinitions`].
const WEAK: u32 = 1 << 31;

/// A group's definitions, (confirm, length, input) by bucket: each bucket's
/// offset into one array.
type GroupDefinitions = (Vec<u32>, Vec<(u64, u32, u32)>);

/// Start fetching a member's ELF header, section-name header and first
/// section headers: its parse reads them first.
fn prefetch_headers(view: ExtractionView<'_, '_>) {
    let ExtractionView::Summary { data, .. } = view else { return };
    let Some(header) = data.get(..64) else { return };
    let shoff = u64::from_le_bytes(header[0x28..0x30].try_into().unwrap_or_default()) as usize;
    let shstrndx = u16::from_le_bytes([header[0x3e], header[0x3f]]) as usize;
    for at in [shoff, shoff + 64, shoff.saturating_add(shstrndx * 64)] {
        if let Some(byte) = data.get(at) {
            bald_parallel_write::prefetch_read(byte);
        }
    }
}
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
    /// Whether an object refers to it with hidden or protected visibility.
    local_ref: AtomicBool,
    /// Index of its definers in the bucket's list when several members
    /// define it, else `NONE`.
    definers: u32,
    /// How many definitions of it are weak, up to two.
    weak: u8,
}

/// A group's definitions in `bucket`.
fn bucket_of((offsets, lists): &GroupDefinitions, bucket: usize) -> &[(u64, u32, u32)] {
    &lists[offsets[bucket] as usize..offsets[bucket + 1] as usize]
}

/// The members that define a name, if there are several.
struct Definers {
    /// In input order, the provider first.
    members: Vec<u32>,
    /// The earliest load time seen of one that meets references: times only fall.
    met: AtomicU32,
    /// The earliest final load time of those after the provider, once asked for, else `UNKNOWN`.
    others: AtomicU32,
}

/// No load time: they are at most the number of inputs, or `NONE`.
const UNKNOWN: u32 = WEAK;

struct Bucket {
    /// Indices into `entries`, hashed by confirm: probes walk 4-byte slots,
    /// not whole entries.
    table: hashbrown::HashTable<u32>,
    /// The bucket's names in insertion order.
    entries: Vec<Entry>,
    definers: Vec<Definers>,
    /// The names that two members define weakly: lld keeps the first that it reads.
    weak: Vec<u32>,
}

/// A name as the map finds it: bucket and entry.
#[derive(Clone, Copy)]
struct Name<'m> {
    entry: &'m Entry,
    definers: Option<&'m Definers>,
}

struct Map {
    buckets: Vec<Bucket>,
}

impl Map {
    #[inline]
    fn lookup(&self, hash: u64, confirm: u64, len: usize) -> Option<(u8, u32)> {
        let shard = hash as usize & (self.buckets.len() - 1);
        let bucket = &self.buckets[shard];
        let &index = bucket.table.find(confirm, |&i| {
            let e = &bucket.entries[i as usize];
            e.confirm == confirm && e.len as usize == len
        })?;
        Some((shard as u8, index))
    }

    #[inline]
    fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<Name<'_>> {
        let (bucket, index) = self.lookup(hash, confirm, len)?;
        Some(self.name(bucket, index))
    }

    #[inline]
    fn name(&self, bucket: u8, index: u32) -> Name<'_> {
        let bucket = &self.buckets[bucket as usize];
        let entry = &bucket.entries[index as usize];
        let definers = bucket.definers.get(entry.definers as usize);
        Name { entry, definers }
    }
}

/// A member's strong reference, resolved once to a slot in the completed map.
#[derive(Clone, Copy)]
struct Ref {
    index: u32,
    bucket: u8,
    local: bool,
}

const _: () = assert!(BUCKETS <= u8::MAX as usize + 1 && std::mem::size_of::<Ref>() <= 8);

impl Ref {
    #[inline]
    fn get(self, map: &Map) -> (Name<'_>, bool) {
        (map.name(self.bucket, self.index), self.local)
    }
}

/// A reference lld takes up at `at`.
#[derive(Clone, Copy)]
struct Reference<'m> {
    name: Name<'m>,
    at: u32,
    local: bool,
}

/// Whether an object or a shared library defines the name of `r` by the time lld takes it up.
#[inline]
fn defined(r: Reference<'_>) -> bool {
    let entry = r.name.entry;
    entry.object.load(Relaxed) <= r.at || (!r.local && entry.shared.load(Relaxed) <= r.at)
}

/// Whether a member loaded before lld takes up `r` defines its name, by the times so far.
#[inline]
fn met(time: &[AtomicU32], r: Reference<'_>) -> bool {
    let Some(definers) = r.name.definers else { return time[r.name.entry.first as usize].load(Relaxed) < r.at };
    if definers.met.load(Relaxed) < r.at {
        return true;
    }
    let earlier = definers.members.iter().map(|&member| time[member as usize].load(Relaxed)).find(|&at| at < r.at);
    earlier.is_some_and(|at| {
        definers.met.fetch_min(at, Relaxed);
        true
    })
}

/// Whether `r` is still unmet when lld takes it up, by final times; None when two definers
/// of its name load at that very time, so only lld's order decides.
#[inline]
fn unmet(time: &[AtomicU32], r: Reference<'_>) -> Option<bool> {
    if defined(r) || time[r.name.entry.first as usize].load(Relaxed) < r.at {
        return Some(false);
    }
    let Some(definers) = r.name.definers else { return Some(true) };
    let mut others = definers.others.load(Relaxed);
    if others == UNKNOWN {
        let times = definers.members[1..].iter().map(|&member| time[member as usize].load(Relaxed));
        others = times.min().unwrap_or(NONE);
        definers.others.store(others, Relaxed);
    }
    match others.cmp(&r.at) {
        std::cmp::Ordering::Less => Some(false),
        std::cmp::Ordering::Equal => None,
        std::cmp::Ordering::Greater => Some(true),
    }
}

/// Whether this link's extraction is one the map decides.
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

/// With `BALD_INTERNAL_VERIFY_ONEPASS=1`, the live inputs of the last
/// selection, left for the engine to make instead.
static PLANNED: Mutex<Option<Vec<bool>>> = Mutex::new(None);

/// Compare the engine's selection with the last verified one-pass selection,
/// if any. Panics on a difference.
pub fn check_plan(live: &[bool]) {
    let Some(planned) = PLANNED.with(Option::take) else {
        return;
    };
    assert!(planned == live, "one-pass extraction selected other members than the engine");
    eprintln!("bald: verified one-pass extraction: {} inputs live", live.iter().filter(|&&live| live).count());
}

/// The parse pipeline a selection feeds: member slots and the per-object hook.
type Parse<'p, 'link> =
    (Option<&'p PreParsed<'link>>, Option<&'p (dyn Fn(&bald_par::Par, usize, &'link ObjectFile<'link>) + Sync)>);

/// A member's strong references, resolved to names once.
type MemberRefs = Once<Box<[Ref]>>;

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
        PLANNED.with(|planned| *planned = Some(selection.live));
        return None;
    }
    Some(selection)
}

#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    par: &Par,
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<Selection> {
    const MAX_DEFERRED: u32 = 1024;
    let keys = storage.name_hash().keys();
    let end = files.len();
    let member = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms, meta)),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let definition = |syms: LazyRows<'_>, meta: &[GsymMeta], index: usize| {
        matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
    };
    if end >= WEAK as usize {
        return None;
    }
    let members = (0..end).filter(|&index| member(index).is_some()).count();
    // One shard per thirty-two members, up to BUCKETS.
    let buckets = (members / 32).next_power_of_two().clamp(1, BUCKETS);
    let mut libraries = Vec::new();
    for (index, file) in files.iter().enumerate() {
        if let ExtractionView::Dso(dso) = file.extraction_view() {
            libraries.push((index, dso));
        }
    }
    let blocked = AtomicBool::new(false);
    // Whether any name has a hidden reference, and any a shared definition:
    // without both, no name can have both, and the map need not be scanned.
    let (any_local, any_shared) = (AtomicBool::new(false), AtomicBool::new(false));

    // Count before scattering in input order. Growing the lists copied
    // about 22 MB into fresh pages on stage-gc x16.
    let groups: Vec<GroupDefinitions> = par
        .into_iter(0..end.div_ceil(GROUP))
        .map(|group| {
            let indices = group * GROUP..((group + 1) * GROUP).min(end);
            let mut offsets = vec![0u32; buckets + 1];
            for index in indices.clone() {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        offsets[(m.h as usize & (buckets - 1)) + 1] += 1;
                    }
                }
            }
            for bucket in 0..buckets {
                offsets[bucket + 1] += offsets[bucket];
            }
            let mut cursor = offsets.clone();
            let mut lists = vec![(0u64, 0u32, 0u32); offsets[buckets] as usize];
            for index in indices {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    let kind = LazyKind::of(syms, meta, row);
                    if matches!(kind, Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common)) && m.len != 0 {
                        let at = &mut cursor[m.h as usize & (buckets - 1)];
                        let weak = if kind == Some(LazyKind::Def) { WEAK } else { 0 };
                        lists[*at as usize] = (m.c, m.len, index as u32 | weak);
                        *at += 1;
                    }
                }
            }
            (offsets, lists)
        })
        .collect();
    let map = Map {
        buckets: par
            .into_iter(0..buckets)
            .map(|bucket| {
                let count: usize = groups.iter().map(|group| bucket_of(group, bucket).len()).sum();
                let mut table: hashbrown::HashTable<u32> = hashbrown::HashTable::with_capacity(count);
                let mut entries: Vec<Entry> = Vec::with_capacity(count);
                let mut definers: Vec<Definers> = Vec::new();
                let mut weak_again = Vec::new();
                for group in &groups {
                    for &(confirm, len, marked) in bucket_of(group, bucket) {
                        let (file, weak) = (marked & !WEAK, marked & WEAK != 0);
                        let found = table.find(confirm, |&i| {
                            let e = &entries[i as usize];
                            e.confirm == confirm && e.len == len
                        });
                        let index = match found {
                            Some(&index) => index as usize,
                            None => {
                                let next = entries.len();
                                entries.push(Entry {
                                    confirm,
                                    len,
                                    first: file,
                                    object: AtomicU32::new(NONE),
                                    shared: AtomicU32::new(NONE),
                                    local_ref: AtomicBool::new(false),
                                    definers: NONE,
                                    weak: 0,
                                });
                                table.insert_unique(confirm, next as u32, |&i| entries[i as usize].confirm);
                                next
                            }
                        };
                        let entry = &mut entries[index];
                        if weak && entry.weak < 2 {
                            entry.weak += 1;
                            if entry.weak == 2 {
                                weak_again.push(index as u32);
                            }
                        }
                        if entry.first != file {
                            if entry.definers == NONE {
                                entry.definers = definers.len() as u32;
                                definers.push(Definers {
                                    members: vec![entry.first],
                                    met: AtomicU32::new(NONE),
                                    others: AtomicU32::new(UNKNOWN),
                                });
                            }
                            let list = &mut definers[entry.definers as usize].members;
                            if list.last() != Some(&file) {
                                list.push(file);
                            }
                        }
                    }
                }
                Bucket { table, entries, definers, weak: weak_again }
            })
            .collect(),
    };
    drop(groups);

    // The objects supply definitions and roots. We can wait to look
    // through the libraries' definitions until we know there is demand.
    let library_roots = AtomicBool::new(false);
    let input_roots: Vec<Vec<Reference<'_>>> = par
        .into_iter(0..end)
        .map_par(|par, index| {
            let mut found = Vec::new();
            match files[index].extraction_view() {
                ExtractionView::Object(object) => {
                    let globals = &object.symbols[object.first_global.min(object.symbols.len())..];
                    if object.versioned_globals {
                        define_default_versions(&map, keys, object, index);
                    }
                    let meta = object.gsym_meta_all();
                    let visit = |row: usize| {
                        let symbol = &globals[row];
                        let m = &meta[row];
                        if m.len == 0 {
                            return None;
                        }
                        let name = map.find(m.h, m.c, m.len as usize)?;
                        if symbol.is_common() {
                            // A COMMON may be upgraded by an archive's
                            // definition: the engine's business.
                            blocked.store(true, Relaxed);
                        } else if !symbol.is_undef() {
                            name.entry.object.fetch_min(index as u32, Relaxed);
                        } else {
                            let local = symbol.st_other & 3 != 0;
                            if local {
                                name.entry.local_ref.store(true, Relaxed);
                                any_local.store(true, Relaxed);
                            }
                            if symbol.binding() != bald_elf_types::STB_WEAK {
                                return Some(Reference { name, at: name.entry.first.max(index as u32), local });
                            }
                        }
                        None
                    };
                    // A generated object can hold most of the roots. Parallel
                    // collection preserves their order and the updates are atomic.
                    let rows = 0..globals.len().min(meta.len());
                    if rows.len() >= 16_384 {
                        return par.into_iter(rows).with_min_len(1024).filter_map(visit).collect();
                    }
                    found.extend(rows.filter_map(visit));
                }
                ExtractionView::Dso(dso) => {
                    // A strong library reference can pull an earlier archive member,
                    // even with --as-needed. Archive names here never contain '@'.
                    // Read matching roots in dynamic-symbol order. Weak references
                    // and later providers depend on earlier weak bindings.
                    let mut ordered = Vec::new();
                    for r in &dso.refs {
                        if r.kind == DsoRefKind::Needed || r.name.contains(&b'@') {
                            continue;
                        }
                        let Some(name) = map.find(
                            bald_input_name::name_bytes_hash(r.name),
                            bald_input_name::name_confirm(keys, r.name),
                            r.name.len(),
                        ) else {
                            continue;
                        };
                        let provider = name.entry.first as usize;
                        if r.kind != DsoRefKind::Strong
                            || provider >= index
                            || files[provider].rank() > files[index].rank()
                        {
                            blocked.store(true, Relaxed);
                            break;
                        }
                        ordered.push((r.symbol_index, Reference { name, at: index as u32, local: false }));
                    }
                    ordered.sort_by_key(|&(ordinal, _)| ordinal);
                    if !ordered.is_empty() {
                        library_roots.store(true, Relaxed);
                        found.extend(ordered.into_iter().map(|(_, r)| r));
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
    let library_roots = library_roots.into_inner();
    // Command-line roots (-u, the entry): forced ones at the start, the rest
    // after the last input.
    let mut extra = Vec::new();
    let forced: rustc_hash::FxHashSet<&[u8]> = roots.forced.iter().map(|name| name.as_bytes()).collect();
    for name in roots.undefined {
        let bytes = name.as_bytes();
        let Some(found) =
            map.find(bald_input_name::name_bytes_hash(bytes), bald_input_name::name_confirm(keys, bytes), bytes.len())
        else {
            continue;
        };
        let early = forced.contains(bytes);
        let referrer = if early { 0 } else { end as u32 };
        extra.push(Reference { name: found, at: found.entry.first.max(referrer), local: false });
    }

    // Retain per-input buffers in order for ties. Split large objects
    // without copying half a million references on the selecting thread.
    let roots_list: Vec<_> = input_roots.iter().chain([&extra]).flat_map(|batch| batch.chunks(1024)).collect();

    // Even a weak hidden reference can require the engine below. Preserve
    // the eager map built by walking a library without an exact key list.
    if roots_list.is_empty()
        && !any_local.load(Relaxed)
        && libraries.iter().all(|(_, dso)| dso.defs.key_slice().is_some())
    {
        return Some(Selection::eager(bald_resolve_extract_types::eager_inputs(files)));
    }

    if !libraries.is_empty() {
        par.iter(&libraries).for_each(|&(index, dso)| {
            for name in dso.defs.keys() {
                let hash = bald_input_name::name_bytes_hash(name);
                let confirm = bald_input_name::name_confirm(keys, name);
                if let Some(found) = map.find(hash, confirm, name.len()) {
                    found.entry.shared.fetch_min(index as u32, Relaxed);
                    any_shared.store(true, Relaxed);
                }
            }
        });
    }
    // A shared definition displaces a lazy symbol, and a hidden or
    // protected reference then leaves the name undefined without making the
    // member lazy again (LLD's Symbol::resolve): the engine's business.
    let shared_and_local = |bucket: &Bucket| {
        bucket.entries.iter().any(|entry| entry.local_ref.load(Relaxed) && entry.shared.load(Relaxed) != NONE)
    };
    if any_local.load(Relaxed) && any_shared.load(Relaxed) && par.iter(&map.buckets).any(shared_and_local) {
        return None;
    }
    {
        // Each member's strong references, resolved once.
        let member_refs: Vec<MemberRefs> = (0..end).map(|_| Once::new()).collect();
        let refs_of = |index: usize| -> &[Ref] {
            member_refs[index].get_or_init(|| {
                let Some((syms, meta)) = member(index) else { return Box::default() };
                (0..syms.len())
                    .filter_map(|row| {
                        let m = &meta[row];
                        let kind = LazyKind::of(syms, meta, row);
                        if kind != Some(LazyKind::StrongUndef) {
                            // Even a weak hidden reference can affect a library's
                            // definition before its next reference is read.
                            if library_roots
                                && kind == Some(LazyKind::WeakUndef)
                                && m.flags & GsymMeta::LOCAL_REFERENCE != 0
                                && m.len != 0
                                && map
                                    .find(m.h, m.c, m.len as usize)
                                    .is_some_and(|name| name.entry.shared.load(Relaxed) != NONE)
                            {
                                blocked.store(true, Relaxed);
                            }
                            return None;
                        }
                        if m.flags & GsymMeta::REGISTER_REFERENCE != 0 || m.len == 0 {
                            return None;
                        }
                        let (bucket, index) = map.lookup(m.h, m.c, m.len as usize)?;
                        Some(Ref { bucket, index, local: m.flags & GsymMeta::LOCAL_REFERENCE != 0 })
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
        let started: Vec<AtomicBool> =
            (0..if pre.is_some() { end } else { 0 }).map(|_| AtomicBool::new(false)).collect();
        let parse_member = |par: &bald_par::Par, index: usize| {
            let (Some(parsed), ExtractionView::Summary { name, data, .. }) = (pre, files[index].extraction_view())
            else {
                return;
            };
            if !bald_performance_policy::extraction::PRODUCTION.spawn_parsed_member(archive_bytes, data.len()) {
                return;
            }
            if let Some((_, meta)) = member(index) {
                parsed.remember_globals(index, meta);
            }
            let origin = (files[index].archive_name_len(), files[index].rank());
            if let Some(object) = parsed.fill(par, storage, index, name, data, origin)
                && let Some(analyze) = on_parsed
            {
                analyze(par, index, object);
            }
        };
        let parse_member = &parse_member;
        let time: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
        // A later reference can be satisfied by a different member reached
        // through a longer chain. Postpone a bounded number until the other
        // proposals have settled, then drain once. The same proof checks both.
        let held = AtomicU32::new(0);
        let later = Mutex::new(Vec::new());
        let propose = |r: Reference<'_>, row: Option<Ref>| -> Option<usize> {
            let provider = r.name.entry.first as usize;
            if time[provider].load(Relaxed) <= r.at || defined(r) || met(&time, r) {
                return None;
            }
            // The second definer cannot load before its input position.
            if let Some(row) = row
                && r.name.definers.is_some_and(|d| d.members[1] < r.at)
                && held.load(Relaxed) < MAX_DEFERRED
                && held.fetch_add(1, Relaxed) < MAX_DEFERRED
            {
                later.with(|list| list.push((r.at, row)));
                return None;
            }
            (time[provider].fetch_min(r.at, Relaxed) > r.at).then_some(provider)
        };
        let planned = par.scope(|par, scope| {
            let mut frontier: Vec<usize> =
                par.iter(&roots_list).flat_map_iter(|batch| batch.iter().filter_map(|&r| propose(r, None))).collect();
            while !frontier.is_empty() {
                frontier.sort_unstable();
                frontier.dedup();
                let starting: Vec<usize> = frontier
                    .iter()
                    .copied()
                    .filter(|&index| started.get(index).is_some_and(|started| !started.swap(true, Relaxed)))
                    .collect();
                // A few members per task, each fetching the next one's headers
                // while it parses.
                for chunk in starting.chunks(PARSE_RUN) {
                    let chunk = chunk.to_vec();
                    scope.spawn(move |par, _| {
                        for (k, &index) in chunk.iter().enumerate() {
                            if let Some(&next) = chunk.get(k + 1) {
                                prefetch_headers(files[next].extraction_view());
                            }
                            parse_member(par, index);
                        }
                    });
                }
                frontier = par
                    .iter(&frontier)
                    .flat_map_iter(|&index| {
                        let at = time[index].load(Relaxed);
                        let mut next = Vec::new();
                        for &row in refs_of(index) {
                            let (name, local) = row.get(&map);
                            next.extend(propose(Reference { name, at: name.entry.first.max(at), local }, Some(row)));
                        }
                        next
                    })
                    .collect();
                if frontier.is_empty() && held.load(Relaxed) != 0 {
                    held.store(MAX_DEFERRED, Relaxed);
                    for (at, row) in later.with(std::mem::take) {
                        let (name, local) = row.get(&map);
                        frontier.extend(propose(Reference { name, local, at }, None));
                    }
                }
            }

            // Fixpoint: every loaded member's time is its earliest valid reference,
            // and no valid reference leaves its provider unloaded.
            let prove = |par: &Par| -> Option<Vec<usize>> {
                let best: Vec<AtomicU32> = (0..end).map(|_| AtomicU32::new(NONE)).collect();
                let consistent = AtomicBool::new(true);
                let ties = Mutex::new(Vec::new());
                // Members whose own time a root or an earlier member's reference gives.
                let led: Vec<AtomicBool> = (0..end).map(|_| AtomicBool::new(false)).collect();
                // Whether another definer meets a reference to a loaded provider: that
                // reference may have proposed the provider before the definer loaded.
                let rivals = AtomicBool::new(false);
                let check = |r: Reference<'_>, referrer: Option<u32>| match unmet(&time, r) {
                    // A reference and a shared definition at the same time
                    // need their order inside that library's dynsym.
                    _ if r.name.entry.shared.load(Relaxed) == r.at => consistent.store(false, Relaxed),
                    // A member's hidden reference to a name a shared library defines
                    // (see above).
                    _ if r.local && r.name.entry.shared.load(Relaxed) != NONE => consistent.store(false, Relaxed),
                    Some(true) => {
                        let provider = r.name.entry.first as usize;
                        if time[provider].load(Relaxed) == NONE {
                            consistent.store(false, Relaxed);
                        }
                        best[provider].fetch_min(r.at, Relaxed);
                        let loaded = time[provider].load(Relaxed);
                        if loaded == r.at && referrer.is_none_or(|at| at < loaded) && !led[provider].load(Relaxed) {
                            led[provider].store(true, Relaxed);
                        }
                    }
                    Some(false) => {
                        if r.name.definers.is_some()
                            && !rivals.load(Relaxed)
                            && time[r.name.entry.first as usize].load(Relaxed) != NONE
                        {
                            rivals.store(true, Relaxed);
                        }
                    }
                    None => ties.with(|ties| ties.push((r.name.entry.first as usize, r.at))),
                };
                par.iter(&roots_list).for_each(|batch| batch.iter().for_each(|&r| check(r, None)));
                let loaded: Vec<usize> =
                    par.into_iter(0..end).filter(|&index| time[index].load(Relaxed) != NONE).collect();
                par.iter(&loaded).for_each(|&index| {
                    let at = time[index].load(Relaxed);
                    for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
                        check(Reference { name, at: name.entry.first.max(at), local }, Some(at));
                    }
                });
                let fixed = par.iter(&loaded).all(|&index| best[index].load(Relaxed) == time[index].load(Relaxed));
                let ties = ties.into_inner();
                let decided = ties.iter().all(|&(provider, at)| {
                    let loaded = time[provider].load(Relaxed);
                    loaded < at || (loaded == at && best[provider].load(Relaxed) == at)
                });
                if !(consistent.load(Relaxed) && fixed && decided) {
                    return None;
                }
                // Members that need each other keep each other's times even if what
                // proposed the first of them was met after all. Then lld loads none.
                let unled = |index: usize| !led[index].load(Relaxed);
                if (rivals.load(Relaxed) || !ties.is_empty()) && loaded.iter().any(|&index| unled(index)) {
                    // What an earlier member's reference leads to is marked above:
                    // only members of the same time can lead to the others.
                    let at = |index: usize| time[index].load(Relaxed);
                    let open: FxHashSet<u32> = loaded.iter().copied().filter(|&index| unled(index)).map(at).collect();
                    let mut frontier: Vec<usize> =
                        loaded.iter().copied().filter(|&index| !unled(index) && open.contains(&at(index))).collect();
                    while !frontier.is_empty() {
                        frontier = par
                            .iter(&frontier)
                            .flat_map_iter(|&index| {
                                let at = time[index].load(Relaxed);
                                let mut next = Vec::new();
                                for (name, local) in refs_of(index).iter().map(|r| r.get(&map)) {
                                    let provider = name.entry.first as usize;
                                    let r = Reference { name, at: name.entry.first.max(at), local };
                                    if time[provider].load(Relaxed) == r.at
                                        && !led[provider].load(Relaxed)
                                        && unmet(&time, r) == Some(true)
                                        && !led[provider].swap(true, Relaxed)
                                    {
                                        next.push(provider);
                                    }
                                }
                                next
                            })
                            .collect();
                    }
                    if loaded.iter().any(|&index| unled(index)) {
                        return None;
                    }
                }
                Some(loaded)
            };
            // A reference can still propose its provider just before
            // another definition loads. Only one plan can pass.
            prove(par).or_else(|| {
                load_in_read_order(&map, &time, &roots_list, &refs_of);
                prove(par)
            })
        });
        let loaded = planned?;
        if blocked.load(Relaxed) {
            return None;
        }

        // The selection, as the engine reports an order-free plan's.
        let mut order = bald_resolve_scan_order::ScanOrder::new(files);
        order.choose_as_lld();
        let mut live = bald_resolve_extract_types::eager_inputs(files);
        let mut by_time: Vec<(u32, usize)> = loaded.iter().map(|&index| (time[index].load(Relaxed), index)).collect();
        par.sort_unstable(&mut by_time);
        if !order_ties(par, &map, &time, &mut by_time, &roots_list, &refs_of, library_roots) {
            return None;
        }
        let mut load_at = Vec::new();
        for &(at, index) in &by_time {
            live[index] = true;
            let at = at as usize;
            let read = if at < end { order.archive_start(at) } else { at };
            if read > order.archive_start(index) {
                load_at.push((index, read));
            }
        }
        Some(Selection {
            order: by_time.into_iter().map(|(_, index)| index).collect(),
            load_at,
            ..Selection::eager(live)
        })
    }
}

/// Set every member's load time as `decide`'s relaxation does, but take the
/// references up one read point after another: those that load at an earlier
/// point are then final. This finds the plan that lld's rules allow if there
/// is one, whatever the relaxation's tasks proposed.
#[cold]
fn load_in_read_order<'m>(
    map: &'m Map,
    time: &[AtomicU32],
    roots: &[&[Reference<'m>]],
    refs_of: &dyn Fn(usize) -> &'m [Ref],
) {
    time.iter().for_each(|time| time.store(NONE, Relaxed));
    for definers in map.buckets.iter().flat_map(|bucket| &bucket.definers) {
        definers.met.store(NONE, Relaxed);
        definers.others.store(UNKNOWN, Relaxed);
    }
    // What only `-u` or the entry asks for is taken up after the last input.
    let mut waiting: Vec<Vec<Reference<'m>>> = vec![Vec::new(); time.len() + 1];
    for &root in roots.iter().copied().flatten() {
        waiting[root.at as usize].push(root);
    }
    let unread = |name: Name<'_>| time[name.entry.first as usize].load(Relaxed) == NONE;
    for at in 0..waiting.len() {
        let mut ready = std::mem::take(&mut waiting[at]);
        while let Some(reference) = ready.pop() {
            if !unread(reference.name) || defined(reference) || met(time, reference) {
                continue;
            }
            let provider = reference.name.entry.first as usize;
            time[provider].store(at as u32, Relaxed);
            for (name, local) in refs_of(provider).iter().map(|r| r.get(map)).filter(|&(name, _)| unread(name)) {
                let next = Reference { name, at: name.entry.first.max(at as u32), local };
                if next.at as usize == at { ready.push(next) } else { waiting[next.at as usize].push(next) }
            }
        }
    }
}

/// Load times with competing weak definitions. LLD keeps the first it reads.
fn weak_ties(par: &Par, map: &Map, time: &[AtomicU32], by_time: &[(u32, usize)]) -> FxHashSet<u32> {
    // Whether several members load at a time, and none of them is known yet to
    // define the same name weakly as another. One such name is enough.
    // What only `-u` or the entry asks for loads after the last input.
    let open: Vec<AtomicBool> = (0..=time.len()).map(|_| AtomicBool::new(false)).collect();
    for pair in by_time.windows(2).filter(|pair| pair[0].0 == pair[1].0) {
        open[pair[0].0 as usize].store(true, Relaxed);
    }
    // The times at which two members with such a name load.
    par.iter(&map.buckets)
        .flat_map_iter(|bucket| {
            let mut found = Vec::new();
            let mut times: Vec<u32> = Vec::new();
            let entries = bucket.weak.iter().map(|&index| &bucket.entries[index as usize]);
            for entry in entries.filter(|entry| entry.definers != NONE) {
                times.clear();
                let at =
                    bucket.definers[entry.definers as usize].members.iter().map(|&at| time[at as usize].load(Relaxed));
                times.extend(at.filter(|&at| at != NONE && open[at as usize].load(Relaxed)));
                if times.len() < 2 {
                    continue;
                }
                times.sort_unstable();
                for pair in times.windows(2).filter(|pair| pair[0] == pair[1]) {
                    open[pair[0] as usize].store(false, Relaxed);
                    found.push(pair[0]);
                }
            }
            found
        })
        .collect()
}

/// Order the members that load together by lld's depth-first walk.
/// Return false if the walk fails to reach a selected member.
/// Members that need each other always load at one time. `by_time` holds each
/// member's time and index, sorted.
fn order_ties<'m>(
    par: &Par,
    map: &'m Map,
    time: &[AtomicU32],
    by_time: &mut [(u32, usize)],
    roots: &[&[Reference<'_>]],
    refs_of: &(dyn Fn(usize) -> &'m [Ref] + Sync),
    library_roots: bool,
) -> bool {
    // A library with a matching reference used to require the ordered
    // engine. Preserve its member order even for ties where no weak
    // definition competes. Other links keep their established order.
    let weak = (!library_roots).then(|| weak_ties(par, map, time, by_time));
    let mut groups: Vec<_> = by_time
        .chunk_by_mut(|a, b| a.0 == b.0)
        .filter(|group| group.len() > 1 && weak.as_ref().is_none_or(|times| times.contains(&group[0].0)))
        .collect();
    if groups.is_empty() {
        return true;
    }
    let mut slots = vec![usize::MAX; time.len() + 1];
    let mut starts: Vec<Vec<Reference<'_>>> = vec![Vec::new(); groups.len()];
    for (slot, group) in groups.iter().enumerate() {
        slots[group[0].0 as usize] = slot;
    }
    for &root in roots.iter().copied().flatten() {
        if let Some(start) = starts.get_mut(slots[root.at as usize]) {
            start.push(root);
        }
    }
    par.iter_mut(&mut groups).zip(&starts).all(|(group, starts)| {
        let at = group[0].0;
        // The provider that a reference loads now, if nothing defines its name yet.
        let loads = |(name, local): (Name<'_>, bool), read: &FxHashSet<usize>| {
            let entry = name.entry;
            let first = entry.first as usize;
            let unread = |member: usize| time[member].load(Relaxed) >= at && !read.contains(&member);
            (time[first].load(Relaxed) == at
                && unread(first)
                && entry.object.load(Relaxed) > at
                && (local || entry.shared.load(Relaxed) > at)
                && name.definers.is_none_or(|all| {
                    let open = all.met.load(Relaxed) >= at && all.members.iter().all(|&member| unread(member as usize));
                    if !open {
                        // (Only this group's walk asks for the name, and what it read stays read.)
                        all.met.store(0, Relaxed);
                    }
                    open
                }))
            .then_some(first)
        };
        let own = group.iter().any(|&(_, member)| member == at as usize).then_some(at as usize);
        let read = bald_resolve_scan_order::depth_first(
            own,
            |from, row| match from {
                Some(member) => refs_of(member).get(row).map(|r| r.get(map)),
                None => starts.get(row).map(|r| (r.name, r.local)),
            },
            loads,
        );
        // A valid group has a path from a root to every member.
        if read.len() != group.len() {
            return false;
        }
        for (slot, member) in group.iter_mut().zip(read) {
            slot.1 = member;
        }
        true
    })
}

/// A default-version definition in an object (`foo@@V`, as `.symver` leaves
/// it) also defines plain `foo`, as in lld: it keeps an archive's `foo` from
/// loading.
#[cold]
fn define_default_versions(map: &Map, keys: &bald_input_name::NameHashKeys, object: &ObjectFile<'_>, index: usize) {
    for (plain, _) in object.default_version_definitions() {
        let hash = bald_input_name::name_bytes_hash(plain);
        if let Some(found) = map.find(hash, bald_input_name::name_confirm(keys, plain), plain.len()) {
            found.entry.object.fetch_min(index as u32, Relaxed);
        }
    }
}
