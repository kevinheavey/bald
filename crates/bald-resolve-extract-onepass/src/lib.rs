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
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed};

/// Name-map shards, by the name's route hash.
const BUCKETS: usize = 64;
/// Inputs per summary-reading task.
const GROUP: usize = 64;
/// Members parsed in turn by one task.
const PARSE_RUN: usize = 4;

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
/// A listed definition: its name's confirm and length and its place
/// (`ORDINAL_BITS`).
type Listed = (u64, u32, u32);
/// Bits of a listed definition's ordinal in its group (the rest: its
/// input's place in the group).
const ORDINAL_BITS: u32 = 26;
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
    /// Its bucket, to find those definers from the entry alone.
    bucket: u8,
    /// Its index among its bucket's names, in insertion (input) order.
    local: u32,
}

struct Bucket {
    /// Indices into `entries`, hashed by confirm.
    table: hashbrown::HashTable<u32>,
    /// The bucket's names in insertion (input) order: by local index, so by
    /// key.
    entries: Vec<Entry>,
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
    /// Per bucket, the key of its first name less one: a name's key is
    /// `base[bucket] + local + 1`, input-ordered within each bucket.
    base: Vec<usize>,
}

impl bald_resolve_names::KeyProbe for Map {
    #[inline]
    fn key(&self, hash: u64, confirm: u64, len: usize) -> Option<usize> {
        let name = self.find(hash, confirm, len)?;
        Some(self.base[name.entry.bucket as usize] + name.entry.local as usize + 1)
    }
}

impl Map {
    #[inline]
    fn find(&self, hash: u64, confirm: u64, len: usize) -> Option<Name<'_>> {
        let bucket = &self.buckets[hash as usize & (self.buckets.len() - 1)];
        let entries = &bucket.entries;
        let &index = bucket.table.find(confirm, |&i| {
            // SAFETY: the table holds indices of `entries` alone.
            let e = unsafe { entries.get_unchecked(i as usize) };
            e.confirm == confirm && e.len as usize == len
        })?;
        // SAFETY: as above.
        let entry = unsafe { entries.get_unchecked(index as usize) };
        Some(self.name(entry))
    }

    /// A name's word for `publish_words`: its key shifted left by two.
    #[inline]
    fn word(&self, entry: &Entry) -> u32 {
        ((self.base[entry.bucket as usize] + entry.local as usize + 1) << 2) as u32
    }

    #[inline]
    fn name<'m>(&'m self, entry: &'m Entry) -> Name<'m> {
        let bucket = &self.buckets[entry.bucket as usize];
        let definers = if entry.definers == NONE { &[][..] } else { &bucket.definers[entry.definers as usize] };
        Name { entry, definers }
    }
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

/// A loaded member's strong references, resolved once, and each of its
/// rows' name words (see `Map::word`).
type MemberRefs = OnceLock<(Box<[Ref]>, Vec<u32>)>;

/// The members lld loads, or None where the engine must decide (`simple`:
/// the caller asks for nothing the engine alone records).
/// Whether [`select`] takes up this link (it may still find a tie only
/// the engine decides): a link it takes publishes row keys, which a link
/// replaying a retained selection would not.
pub fn applies<'link, T: ExtractionInput<'link>>(files: &[T], roots: &Roots<'_>, simple: bool) -> bool {
    // Links without archive members are the engine's at no cost.
    let lazy = |file: &T| matches!(file.extraction_view(), ExtractionView::Summary { lazy: true, .. });
    simple && files.iter().any(lazy) && eligible(files, roots)
}

pub fn select<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    parse: Parse<'_, 'link>,
    simple: bool,
) -> Option<Selection> {
    if !applies(files, roots, simple) {
        return None;
    }
    let (selection, names) = decide(storage, files, roots, parse)?;
    if bald_env::verify_onepass() {
        *PLANNED.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(selection.live);
        return None;
    }
    let ((bound, inputs), map) = names;
    // Row words are 32-bit: a larger map's are not published.
    if bound <= u32::MAX as usize {
        bald_resolve_name_keys::publish_words(storage, Box::new(map), bound, inputs);
    }
    Some(selection)
}

#[expect(clippy::too_many_lines, reason = "one pass, read top to bottom")]
fn decide<'link, T: ExtractionInput<'link>>(
    storage: &'link bald_input_storage::LinkStorage,
    files: &[T],
    roots: &Roots<'_>,
    (pre, on_parsed): Parse<'_, 'link>,
) -> Option<(Selection, Names)> {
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
    // A listed definition holds its input's place in the group (top bits)
    // and its ordinal among the group's definitions; each member's first
    // ordinal is kept apart.
    let groups: Vec<(Vec<Vec<Listed>>, Vec<u32>)> = (0..end.div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut lists: Vec<Vec<(u64, u32, u32)>> = (0..buckets).map(|_| Vec::new()).collect();
            let mut starts = vec![0u32; GROUP];
            let mut ordinal = 0u32;
            for index in group * GROUP..((group + 1) * GROUP).min(end) {
                let Some((syms, meta)) = member(index) else { continue };
                let place = ((index - group * GROUP) as u32) << ORDINAL_BITS;
                starts[index - group * GROUP] = ordinal;
                for (row, m) in meta.iter().enumerate() {
                    if definition(syms, meta, row) && m.len != 0 {
                        if !dso_refs.is_empty() && referenced_by_dso(m) {
                            blocked.store(true, Relaxed);
                        }
                        if ordinal >= 1 << ORDINAL_BITS {
                            blocked.store(true, Relaxed);
                        }
                        lists[m.h as usize & (buckets - 1)].push((m.c, m.len, place | ordinal));
                        ordinal += 1;
                    }
                }
            }
            (lists, starts)
        })
        .collect();
    if blocked.load(Relaxed) {
        return None;
    }
    // Per bucket, its names built from each group's list in turn, and each
    // listed definition's name's local index in that order.
    let built: Vec<(Bucket, Vec<u32>)> = (0..buckets)
        .into_par_iter()
        .map(|bucket| {
            let count: usize = groups.iter().map(|group| group.0[bucket].len()).sum();
            let mut table: hashbrown::HashTable<u32> = hashbrown::HashTable::with_capacity(count);
            let mut entries: Vec<Entry> = Vec::with_capacity(count);
            let mut definers: Vec<Vec<u32>> = Vec::new();
            let mut locals = Vec::with_capacity(count);
            for (group, (lists, _)) in groups.iter().enumerate() {
                for &(confirm, len, packed) in &lists[bucket] {
                    let file = (group * GROUP) as u32 + (packed >> ORDINAL_BITS);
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
                                bucket: bucket as u8,
                                local: next as u32,
                            });
                            table.insert_unique(confirm, next as u32, |&i| entries[i as usize].confirm);
                            next
                        }
                    };
                    let entry = &mut entries[index];
                    locals.push(entry.local);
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
            (Bucket { table, entries, definers }, locals)
        })
        .collect();
    let (buckets_built, locals): (Vec<Bucket>, Vec<Vec<u32>>) = built.into_iter().unzip();
    let mut map = Map { buckets: buckets_built, base: Vec::new() };
    map.base = map
        .buckets
        .iter()
        .scan(0usize, |total, bucket| {
            let base = *total;
            *total += bucket.entries.len();
            Some(base)
        })
        .collect();
    // Per group, its listed definitions' words by ordinal: members read
    // them in row order.
    // (A bucket's locals run group by group: each group's start in them.)
    let offsets: Vec<Vec<usize>> = (0..buckets)
        .map(|bucket| {
            groups
                .iter()
                .scan(0usize, |at, group| {
                    let start = *at;
                    *at += group.0[bucket].len();
                    Some(start)
                })
                .collect()
        })
        .collect();
    let def_words: Vec<Vec<u32>> = (0..groups.len())
        .into_par_iter()
        .map(|group| {
            let lists = &groups[group].0;
            let mut words = vec![0u32; lists.iter().map(Vec::len).sum()];
            for (bucket, list) in lists.iter().enumerate() {
                let locals = &locals[bucket][offsets[bucket][group]..];
                for (&(_, _, packed), &local) in list.iter().zip(locals) {
                    words[(packed & ((1 << ORDINAL_BITS) - 1)) as usize] =
                        ((map.base[bucket] + local as usize + 1) << 2) as u32;
                }
            }
            words
        })
        .collect();
    let starts: Vec<Vec<u32>> = groups.into_iter().map(|(_, starts)| starts).collect();
    drop((locals, offsets));

    // Objects' and shared libraries' definitions of archive names, and the
    // objects' references to them (the roots, made when the object is read);
    // and each object row's name word.
    let object_roots: Vec<(Vec<Reference<'_>>, Vec<u32>)> = (0..end)
        .into_par_iter()
        .map(|index| {
            let mut found = Vec::new();
            let mut words = Vec::new();
            match files[index].extraction_view() {
                ExtractionView::Object(object) => {
                    let globals = &object.symbols[object.first_global.min(object.symbols.len())..];
                    words = vec![0; object.gsym_meta_all().len()];
                    for ((symbol, m), word) in globals.iter().zip(object.gsym_meta_all()).zip(&mut words) {
                        if m.len == 0 {
                            continue;
                        }
                        let Some(name) = map.find(m.h, m.c, m.len as usize) else { continue };
                        *word = map.word(name.entry);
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
            (found, words)
        })
        .collect();
    let (object_roots, mut object_words): (Vec<_>, Vec<_>) = object_roots.into_iter().unzip();
    // A shared definition displaces a lazy symbol, and a hidden or
    // protected reference then leaves the name undefined without making the
    // member lazy again (LLD's Symbol::resolve): the engine's business.
    let shared_and_local = |bucket: &Bucket| {
        bucket.entries.iter().any(|entry| entry.local_ref.load(Relaxed) && entry.shared.load(Relaxed) != NONE)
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
        &member_refs[index]
            .get_or_init(|| {
                let Some((syms, meta)) = member(index) else { return Default::default() };
                let mut words = vec![0; meta.len()];
                let mut refs = Vec::new();
                // This member's listed definitions, in row order.
                let group = index / GROUP;
                let mut cursor = starts[group][index - group * GROUP] as usize;
                for (row, (m, word)) in meta.iter().zip(&mut words).enumerate() {
                    if m.len == 0 {
                        continue;
                    }
                    if definition(syms, meta, row) {
                        *word = def_words[group][cursor];
                        cursor += 1;
                        continue;
                    }
                    let Some(name) = map.find(m.h, m.c, m.len as usize) else { continue };
                    *word = map.word(name.entry);
                    if LazyKind::of(syms, meta, row) == Some(LazyKind::StrongUndef)
                        && m.flags & GsymMeta::REGISTER_REFERENCE == 0
                    {
                        refs.push(Ref::new(name.entry, m.flags & GsymMeta::LOCAL_REFERENCE != 0));
                    }
                }
                (refs.into_boxed_slice(), words)
            })
            .0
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
            let starting: Vec<usize> = frontier
                .iter()
                .copied()
                .filter(|&index| started.get(index).is_some_and(|started| !started.swap(true, Relaxed)))
                .collect();
            // A few members per task, each fetching the next one's headers
            // while it parses.
            for chunk in starting.chunks(PARSE_RUN) {
                let chunk = chunk.to_vec();
                scope.spawn(move |_| {
                    for (k, &index) in chunk.iter().enumerate() {
                        if let Some(&next) = chunk.get(k + 1) {
                            prefetch_headers(files[next].extraction_view());
                        }
                        parse_member(index);
                    }
                });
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
    let mut words: Vec<Vec<u32>> = (object_words.par_iter_mut().zip(member_refs.into_par_iter()))
        .map(|(object, member)| member.into_inner().map_or_else(|| std::mem::take(object), |(_, words)| words))
        .collect();
    drop(object_words);
    let names = (row_names(files, &map, &live, &mut words), map);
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
        names,
    ))
}

/// Each live input's rows' names, for resolution (`publish_words`): the key
/// bound, and per input its metadata address and words (a map name's key
/// shifted left by two; zero for a name the map lacks).
type Names = ((usize, Vec<(usize, Vec<u32>)>), Map);

/// The map name of every row of every live input: `words` holds the rows
/// selection probed (every object row, every loaded member's, its listed
/// definitions from the lists the map was built from); any other input's
/// rows take one probe each.
fn row_names<'link, T: ExtractionInput<'link>>(
    files: &[T],
    map: &Map,
    live: &[bool],
    words: &mut [Vec<u32>],
) -> (usize, Vec<(usize, Vec<u32>)>) {
    let total: usize = map.buckets.iter().map(|bucket| bucket.entries.len()).sum();
    let meta_of = |index: usize| match files[index].extraction_view() {
        ExtractionView::Object(object) => Some(object.gsym_meta_all()),
        ExtractionView::Summary { meta, .. } => Some(meta),
        ExtractionView::Dso(_) => None,
    };
    // Inputs selection did not probe.
    words.par_iter_mut().enumerate().for_each(|(index, words)| {
        let Some(meta) = meta_of(index).filter(|meta| live[index] && words.len() != meta.len()) else { return };
        *words =
            meta.iter()
                .map(|m| {
                    if m.len == 0 {
                        0
                    } else {
                        map.find(m.h, m.c, m.len as usize).map_or(0, |name| map.word(name.entry))
                    }
                })
                .collect();
    });
    let inputs = (0..words.len())
        .filter(|&index| live[index])
        .filter_map(|index| Some((meta_of(index)?.as_ptr() as usize, std::mem::take(&mut words[index]))))
        .collect();
    ((total + 1) << 2, inputs)
}
