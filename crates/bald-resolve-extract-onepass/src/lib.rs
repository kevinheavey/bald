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
use rayon::prelude::*;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering::Relaxed};

/// Name-map shards, by the name's route hash.
const BUCKETS: usize = 64;
/// Inputs per summary-reading task.
const GROUP: usize = 64;
const NONE: u32 = u32::MAX;
/// In `Entry::len`: an object refers to the name with hidden or protected
/// visibility.
const LOCAL: u32 = 1 << 31;

/// One archive-defined name.
struct Entry {
    confirm: u64,
    /// The name's length, and [`LOCAL`].
    len: AtomicU32,
    /// The first member defining it, by input position: lld's provider.
    first: u32,
    /// The earliest object (regular) and shared-library definitions.
    object: AtomicU32,
    shared: AtomicU32,
    /// Index of its definers in the bucket's list when several members
    /// define it, else `NONE`.
    definers: u32,
    /// Its key: one plus its index, in its bucket's range (`Map::ranges`).
    key: u32,
}
const _: [(); 32] = [(); std::mem::size_of::<Entry>()];

impl Entry {
    #[inline]
    fn is(&self, confirm: u64, len: usize) -> bool {
        self.confirm == confirm && (self.len.load(Relaxed) & !LOCAL) as usize == len
    }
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
    /// Bucket `b`'s entries have the indexes `ranges[b]..ranges[b + 1]`,
    /// room for each of its definitions, a multiple of `KEY_WORD` long.
    ranges: Vec<usize>,
}

impl Map {
    #[inline]
    fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<Name<'_>> {
        let bucket = &self.buckets[hash as usize & (self.buckets.len() - 1)];
        let entry = bucket.table.find(confirm, |e| e.is(confirm, len))?;
        Some(self.name(entry))
    }

    #[inline]
    fn name<'m>(&'m self, entry: &'m Entry) -> Name<'m> {
        if entry.definers == NONE {
            return Name { entry, definers: &[] };
        }
        let bucket = self.ranges.partition_point(|&start| start < entry.key as usize) - 1;
        Name { entry, definers: &self.buckets[bucket].definers[entry.definers as usize] }
    }

    /// Whether the buckets partition the keys the way resolution's shards
    /// partition names (`bald_resolve_names::KeyTable::key_ranges`).
    fn keyed(&self) -> bool {
        self.buckets.len() >= bald_input_types::NAME_SHARDS
    }
}

impl bald_resolve_names::KeyProbe for Map {
    #[inline]
    fn key(&self, hash: u64, confirm: u64, len: usize) -> Option<usize> {
        self.find(hash, confirm, len).map(|name| name.entry.key as usize)
    }
}

impl bald_resolve_names::KeyTable for Map {
    fn name_key_bound(&self) -> usize {
        self.ranges.last().map_or(0, |end| end + 1)
    }
    fn key_ranges(&self) -> Option<&[usize]> {
        self.keyed().then_some(&self.ranges[..])
    }
    fn filters_definitions(&self) -> bool {
        false
    }
}

/// `words` as atomics, in place: a zeroed allocation needs no pass to
/// initialize, and the build's tasks write disjoint rows of it.
fn atomic_words(words: Vec<usize>) -> Vec<AtomicUsize> {
    let mut words = std::mem::ManuallyDrop::new(words);
    // SAFETY: AtomicUsize has usize's size, alignment and bit validity.
    unsafe { Vec::from_raw_parts(words.as_mut_ptr().cast::<AtomicUsize>(), words.len(), words.capacity()) }
}

/// The inverse of [`atomic_words`], once no task writes.
fn plain_words(words: Vec<AtomicUsize>) -> Vec<usize> {
    let mut words = std::mem::ManuallyDrop::new(words);
    // SAFETY: as in `atomic_words`; the Vec is owned, so nothing else reads it.
    unsafe { Vec::from_raw_parts(words.as_mut_ptr().cast::<usize>(), words.len(), words.capacity()) }
}

/// The keys one-pass selection resolved the loaded members' rows to, for
/// resolution to number names by (`bald_resolve_name_keys`).
struct Keys<'link> {
    map: &'link Map,
    words: Vec<usize>,
    /// (metadata address, first word, row count) per loaded member.
    members: Vec<(usize, usize, usize)>,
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
    fn get(self, map: &Map) -> (Name<'_>, bool) {
        // SAFETY: built by `new` from an entry `map` holds, which lives as
        // long as `map`; the low bit is the flag, not part of the address.
        let entry = unsafe { &*((self.0 & !1) as *const Entry) };
        (map.name(entry), self.0 & 1 != 0)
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
    let (selection, keys) = decide(storage, files, roots, parse)?;
    if bald_env::verify_onepass() {
        *PLANNED.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(selection.live);
        return None;
    }
    if let Some(Keys { map, words, members }) = keys {
        // The table first: publishing it clears the rows.
        bald_resolve_name_keys::publish_key_table(storage, map);
        bald_resolve_name_keys::publish_key_words(
            storage,
            bald_resolve_names::KeyTable::name_key_bound(map),
            words,
            &members,
        );
    }
    Some(selection)
}

#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<(Selection, Option<Keys<'link>>)> {
    let keys = storage.name_hash().keys();
    let end = files.len();
    let member = |index: usize| match files[index].extraction_view() {
        ExtractionView::Summary { syms, meta, lazy: true, .. } => Some((syms, meta)),
        ExtractionView::Object(_) | ExtractionView::Summary { .. } | ExtractionView::Dso(_) => None,
    };
    let definition = |syms: LazyRows<'_>, meta: &[GsymMeta], index: usize| {
        matches!(LazyKind::of(syms, meta, index), Some(LazyKind::Def | LazyKind::StrongDef | LazyKind::Common))
    };
    let members = (0..end).filter(|&index| member(index).is_some()).count();
    // One shard per thirty-two members, up to BUCKETS.
    let buckets = (members / 32).next_power_of_two().clamp(1, BUCKETS);
    // A shared library's reference to an archive name binds by lld's order:
    // the engine's business. Archive names hold no `@` here, so only plain
    // references can name one: those are checked as definitions are read,
    // before the map is built.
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
    // Whether any name has a hidden reference, and any a shared definition:
    // without both, no name can have both, and the map need not be scanned.
    let (any_local, any_shared) = (AtomicBool::new(false), AtomicBool::new(false));

    // One pass over the members' summaries: each definition into its
    // bucket's list, grouped by input so the map is built in input order.
    let groups: Vec<Vec<Vec<(u64, u32, u32, u32)>>> = (0..end.div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut lists: Vec<Vec<(u64, u32, u32, u32)>> = (0..buckets).map(|_| Vec::new()).collect();
            for index in group * GROUP..((group + 1) * GROUP).min(end) {
                let Some((syms, meta)) = member(index) else { continue };
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        if !dso_refs.is_empty() && referenced_by_dso(m) || m.len & LOCAL != 0 {
                            blocked.store(true, Relaxed);
                        }
                        lists[m.h as usize & (buckets - 1)].push((m.c, m.len, index as u32, row as u32));
                    }
                }
            }
            lists
        })
        .collect();
    if blocked.load(Relaxed) {
        return None;
    }
    // Each bucket's keys: room for each of its definitions, in words of
    // KEY_WORD, so the buckets partition the keys as resolution's shards do
    // the names when there are at least as many buckets as shards.
    let mut ranges = Vec::with_capacity(buckets + 1);
    ranges.push(0usize);
    for bucket in 0..buckets {
        let count: usize = groups.iter().map(|group| group[bucket].len()).sum();
        ranges.push(ranges[bucket] + count.next_multiple_of(bald_resolve_names::KEY_WORD));
    }
    // One key word (key shifted left by two) per lazy member row, which the
    // build and the members' reference resolution fill: resolution then
    // takes each row's key instead of hashing its name again.
    let keyed = buckets >= bald_input_types::NAME_SHARDS;
    let mut starts = Vec::with_capacity(if keyed { end + 1 } else { 0 });
    if keyed {
        starts.push(0usize);
        for index in 0..end {
            starts.push(starts[index] + member(index).map_or(0, |(_, meta)| meta.len()));
        }
    }
    let words = atomic_words(vec![0usize; starts.last().copied().unwrap_or(0)]);
    let word = |index: usize, row: usize, key: u32| {
        if keyed {
            words[starts[index] + row].store((key as usize) << 2, Relaxed);
        }
    };
    // Each bucket's keys in the order its build met its definitions: a
    // second pass writes them group by group, each group's rows together,
    // instead of every bucket scattering writes over all the rows.
    let (built, ordered): (Vec<Bucket>, Vec<Vec<u32>>) = (0..buckets)
            .into_par_iter()
            .map(|bucket| {
                let count: usize = groups.iter().map(|group| group[bucket].len()).sum();
                let mut table: hashbrown::HashTable<Entry> = hashbrown::HashTable::with_capacity(count);
                let mut definers: Vec<Vec<u32>> = Vec::new();
                let mut next = ranges[bucket] as u32;
                let mut ordered = Vec::with_capacity(if keyed { count } else { 0 });
                for group in &groups {
                    for &(confirm, len, file, _) in &group[bucket] {
                        let entry = table
                            .entry(confirm, |e| e.is(confirm, len as usize), |e| e.confirm)
                            .or_insert_with(|| {
                                next += 1;
                                Entry {
                                    confirm,
                                    len: AtomicU32::new(len),
                                    first: file,
                                    object: AtomicU32::new(NONE),
                                    shared: AtomicU32::new(NONE),
                                    definers: NONE,
                                    key: next,
                                }
                            })
                            .into_mut();
                        if keyed {
                            ordered.push(entry.key);
                        }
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
                (Bucket { table, definers }, ordered)
            })
            .unzip();
    if keyed {
        // Where each group's run of each bucket's keys starts.
        let mut at = vec![0usize; buckets];
        let firsts: Vec<Vec<usize>> = groups
            .iter()
            .map(|group| {
                let first = at.clone();
                for (bucket, list) in group.iter().enumerate() {
                    at[bucket] += list.len();
                }
                first
            })
            .collect();
        groups.par_iter().zip(&firsts).for_each(|(group, first)| {
            for (bucket, list) in group.iter().enumerate() {
                let keys = &ordered[bucket][first[bucket]..first[bucket] + list.len()];
                for (&(_, _, file, row), &key) in list.iter().zip(keys) {
                    word(file as usize, row as usize, key);
                }
            }
        });
    }
    let map = Map { buckets: built, ranges };
    // Retained for the link: resolution numbers names by its keys.
    let map: &'link Map = storage.retain(map);
    drop(groups);

    // Objects' and shared libraries' definitions of archive names, and the
    // objects' references to them (the roots, made when the object is read).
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
                        } else {
                            let local = symbol.st_other & 3 != 0;
                            if local {
                                name.entry.len.fetch_or(LOCAL, Relaxed);
                                any_local.store(true, Relaxed);
                            }
                            if symbol.binding() != bald_elf_types::STB_WEAK {
                                found.push(Reference { name, at: name.entry.first.max(index as u32), local });
                            }
                        }
                    }
                }
                ExtractionView::Dso(dso) => {
                    for name in dso.defs.keys() {
                        let hash = bald_input_name::name_bytes_hash(name);
                        let confirm = bald_input_name::name_confirm(keys, name);
                        if let Some(found) = map.find(hash, confirm, name.len()) {
                            found.entry.shared.fetch_min(index as u32, Relaxed);
                            any_shared.store(true, Relaxed);
                        }
                    }
                }
                ExtractionView::Summary { .. } => {}
            }
            found
        })
        .collect();
    // A shared definition displaces a lazy symbol, and a hidden or
    // protected reference then leaves the name undefined without making the
    // member lazy again (LLD's Symbol::resolve): the engine's business.
    let shared_and_local = |bucket: &Bucket| {
        bucket.table.iter().any(|entry| entry.len.load(Relaxed) & LOCAL != 0 && entry.shared.load(Relaxed) != NONE)
    };
    if blocked.load(Relaxed)
        || any_local.load(Relaxed) && any_shared.load(Relaxed) && map.buckets.par_iter().any(shared_and_local)
    {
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
    let member_refs: Vec<MemberRefs> = (0..end).map(|_| OnceLock::new()).collect();
    let refs_of = |index: usize| -> &[Ref] {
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
                    word(index, row, name.entry.key);
                    Some(Ref::new(name.entry, m.flags & GsymMeta::LOCAL_REFERENCE != 0))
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
    let keys = keyed.then(|| {
        let members = (by_time.iter())
            .filter_map(|&(_, index)| member(index).map(|(_, meta)| (meta.as_ptr() as usize, starts[index], meta.len())))
            .collect();
        Keys { map, words: plain_words(words), members }
    });
    let selection = Selection {
        live,
        order: by_time.into_iter().map(|(_, index)| index).collect(),
        load_order: None,
        load_at,
        script_undefined: None,
        script_provided: None,
        script_definitions: Vec::new(),
    };
    Some((selection, keys))
}
