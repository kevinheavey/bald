//! A relink whose command line differs from the cached link's only in
//! rustc's codegen-unit objects: rustc gives a
//! binary crate's items to codegen units as it sees fit, and passes each as
//! a direct input. The rest of the command line is proved unchanged by a
//! hash that leaves those objects out, kept beside the cache; the cache's
//! input manifest is rebuilt for the new set when the patch commits.

use bald_args_common::{Input, InputKind};
use bald_fast_relink_cache::manifest;
use bald_fast_relink_commit::transaction::Transaction;
use bald_fast_relink_plan::input::InputManifest;
use bald_fast_relink_plan::{CacheRenamePlan, CacheUpdatePlan, ChangedInput, Churn, ForeignChanges};
use bald_input_cache_format::{CacheEntryRecord, Loaded};
use bald_input_cache_notes::{CacheNotesCursor, note_stamp_field_offset};
use bald_input_cache_state::{CacheCommit, CacheRead, args_identity};
use bald_input_name::{NoteTime, stable_input_name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::num::NonZeroU64;

mod order;

const CACHE: &str = "the relink cache is unreadable";

/// A link's argument hashes, kept beside its cache: the strict one, which
/// the cache records too, and the one without codegen units.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Record {
    strict: u64,
    churn: u64,
}

fn record_path(cache: CacheRead<'_>) -> Option<std::path::PathBuf> {
    Some(bald_input_cache_io::side_file(cache.cache_path()?, ".elf-churn"))
}

/// The record the previous link of this output left, after leaving this
/// link's in its place. A link that fails leaves a record its cache does
/// not match.
pub fn exchange(cache: CacheRead<'_>) -> Option<Record> {
    let current = args_identity(cache).map(|args| Record { strict: args.args_hash(), churn: args.churn_args_hash() });
    // The full cache certifies an ordinary command whose two hashes agree.
    // A prior generation's certificate cannot follow a positional rename.
    let loaded = cache.loaded();
    let certified = loaded
        .and_then(|loaded| loaded.strict_churn.for_command(loaded.recorded_command().strict()))
        .map(|strict| Record { strict: strict.get(), churn: strict.get() });
    if let Some(record) = current
        && record.strict != 0
        && record.strict == record.churn
        && (certified == current || loaded.is_none() && bald_input_cache_state::incremental_enabled(cache))
    {
        return certified;
    }
    let path = record_path(cache)?;
    let previous = bald_input_cache_io::read_regular(&path).ok().and_then(|bytes| {
        let bytes: [u8; 16] = bytes.try_into().ok()?;
        let word = |at: usize| bytes[at..at + 8].try_into().map(u64::from_le_bytes);
        Some(Record { strict: word(0).ok()?, churn: word(8).ok()? })
    });
    match current.filter(|record| record.churn != 0) {
        Some(record) if previous != Some(record) => {
            let mut bytes = record.strict.to_le_bytes().to_vec();
            bytes.extend(record.churn.to_le_bytes());
            bald_input_cache_io::write_side_record(&path, bytes);
        }
        Some(_) => {}
        None if previous.is_some() => {
            let _ = std::fs::remove_file(&path);
        }
        None => {}
    }
    certified.or(previous)
}

/// What changed since the cached link, whose record `previous` is, when
/// its command line differs from this link's only in codegen units.
pub fn churned(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    previous: Option<Record>,
    inputs: &[Input<'_>],
) -> Result<ForeignChanges, String> {
    if !units_first(inputs) {
        return Err("a codegen unit follows an archive or library".into());
    }
    churned_paths(par, cache, previous, bald_fast_relink_probe::direct_input_paths(inputs).collect())
}

/// Whether no codegen unit follows an archive or library. An object after one could resolve against it
/// differently: rustc's units all come before them.
fn units_first(inputs: &[Input<'_>]) -> bool {
    let mut objects = true;
    for input in inputs {
        let path = direct_path(input);
        let object = path.ends_with(".o");
        if object && !objects && path.ends_with(".rcgu.o") {
            return false;
        }
        objects &= object;
    }
    true
}

/// The path of an input that the command names as a file, else nothing.
fn direct_path<'a>(input: &'a Input<'_>) -> &'a str {
    match &input.kind {
        InputKind::File(path) if input.direct => path.as_ref(),
        InputKind::File(_)
        | InputKind::NativeFile(_)
        | InputKind::ScriptFile(_)
        | InputKind::Lib(_)
        | InputKind::Framework(_) => "",
    }
}

/// [`churned`] for a link whose direct inputs are `current`, in order, and
/// whose codegen units come before any archive or library.
pub fn churned_paths(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    previous: Option<Record>,
    current: Vec<&str>,
) -> Result<ForeignChanges, String> {
    let loaded = cache.loaded().ok_or(CACHE)?;
    let args = args_identity(cache).ok_or(CACHE)?;
    let previous = previous.ok_or("no record of the cached link's arguments")?;
    if !only_units_differ(
        (args.churn_args_hash(), args.rename_args_hash()),
        loaded.recorded_command().strict(),
        previous,
    ) {
        return Err("the command line changed in more than its codegen units".into());
    }
    if cache.chroot().is_some() {
        return Err("a link under a root does not re-place codegen units".into());
    }
    let decoded = loaded.decode_notes().ok_or(CACHE)?;
    let (files, cursor) = manifest::decode_files(decoded.cursor, decoded.counts.notes).ok_or(CACHE)?;
    let (Absent { misses, warnings, plugin }, cursor) = decode_absent(cursor, decoded.counts.misses).ok_or(CACHE)?;
    if plugin {
        return Err("the previous link ran LTO, so only an unchanged relink can reuse it".into());
    }
    let old = decode_direct(cursor, decoded.counts.direct_inputs).ok_or(CACHE)?;
    // Each path's stable name, once: a Rust build's few hundred units are
    // named here for both links.
    let (old_stable, now_stable) = (stable_names(&old), stable_names(&current));
    let (old_names, now_names) = (borrowed(&old_stable), borrowed(&now_stable));
    let was = by_name(&old, &old_names).ok_or(ALIKE)?;
    let now = by_name(&current, &now_names).ok_or(ALIKE)?;
    same_order(&old_names, &now_names, &was, &now)?;
    // The inputs both links have, where each is now: their cache records
    // move with them.
    let fates = manifest::fates(&old, &old_names, &now);
    let rename = CacheRenamePlan {
        key_checks: Vec::new(),
        writes: Vec::new(),
        renamed: Vec::new(),
        args_hash: args.args_hash(),
        rename_args_hash: args.rename_args_hash(),
    };
    let (removed, rename) = followed(loaded, &old, &fates, rename)?;
    let added = came(&current, &now_names, &was)?;
    let files = manifest::churned(files, &fates);
    let inputs = InputManifest { files, misses, warnings, rename: Some(rename), null_only: false };
    let (plan, mut files) = proved(par, cache, inputs)?;
    files.extend(read_all(par, &added)?);
    let direct = current.iter().map(|&path| path.to_owned()).collect();
    Ok(ForeignChanges { cache: plan, files, churn: Some(Churn { direct, removed, added }) })
}

/// Why inputs cannot be paired by their stable names.
const ALIKE: &str = "two direct inputs have one name";

/// Whether the command is that of `previous`, the cached link, but for its codegen units. `churn` is its
/// hash without them and `rename` the one without names. `recorded` is what the cache has of its command.
#[inline(always)]
fn only_units_differ((churn, rename): (u64, u64), recorded: Option<NonZeroU64>, previous: Record) -> bool {
    churn != 0
        && rename != 0
        && recorded.is_some_and(|strict| strict.get() == previous.strict)
        && previous.churn == churn
}

/// What the cached link looked for in vain, and what is kept beside those paths.
struct Absent<'link> {
    misses: Vec<Cow<'link, str>>,
    warnings: Vec<&'link str>,
    /// An LTO plugin saw the inputs.
    plugin: bool,
}

fn decode_absent(cursor: CacheNotesCursor<'_>, count: usize) -> Option<(Absent<'_>, CacheNotesCursor<'_>)> {
    let absent = Absent { misses: Vec::new(), warnings: Vec::new(), plugin: false };
    manifest::repeated(count, (absent, cursor), |(absent, mut cursor)| {
        let path = cursor.next_path()?.path;
        Some((absent.with(path), cursor))
    })
}

impl<'link> Absent<'link> {
    #[inline(always)]
    fn with(mut self, path: &'link str) -> Self {
        if bald_input_cache_notes::environment::is_probe(path) {
            return self;
        }
        if bald_input_cache_notes::null_only::is_marker(path) {
            self.plugin = true;
            return self;
        }
        if bald_input_cache_notes::null_only::is_reserved(path) {
            return self;
        }
        match bald_input_cache_notes::replayed_warning(path) {
            Some(warning) => self.warnings.push(warning),
            None => self.misses.push(Cow::Borrowed(path)),
        }
        self
    }
}

/// The inputs that the cached link's command named. Nothing follows them.
fn decode_direct(cursor: CacheNotesCursor<'_>, count: usize) -> Option<Vec<&str>> {
    let (old, cursor) = manifest::repeated(count, (Vec::with_capacity(count), cursor), |(mut old, mut cursor)| {
        old.push(cursor.next_path()?.path);
        Some((old, cursor))
    })?;
    if cursor.is_finished() { Some(old) } else { None }
}

fn stable_names<'a>(paths: &[&'a str]) -> Vec<Cow<'a, str>> {
    paths.iter().map(|path| stable_input_name(path)).collect()
}

fn borrowed<'a>(names: &'a [Cow<'_, str>]) -> Vec<&'a str> {
    names.iter().map(|name| &**name).collect()
}

/// Refuse retained inputs in another order, which could resolve otherwise.
fn same_order(
    old: &[&str],
    now: &[&str],
    was: &FxHashMap<&str, &str>,
    is: &FxHashMap<&str, &str>,
) -> Result<(), String> {
    let (old, now) = (retained(old, is), retained(now, was));
    if old == now { Ok(()) } else { reordered_rlibs(&old, &now, is) }
}

/// Those of `names` that the `other` command has too.
fn retained<N: Copy + Eq + std::hash::Hash, P>(names: &[N], other: &FxHashMap<N, P>) -> Vec<N> {
    let mut retained = Vec::new();
    for &name in names {
        if other.contains_key(&name) {
            retained.push(name);
        }
    }
    retained
}

/// The inputs that came, which the cached link had under none of its names (`was`). Only codegen units may.
fn came(current: &[&str], names: &[&str], was: &FxHashMap<&str, &str>) -> Result<Vec<String>, String> {
    let mut added = Vec::new();
    for (index, &path) in current.iter().enumerate() {
        if !was.contains_key(names[index]) {
            added.push(unit(path)?);
        }
    }
    Ok(added)
}

fn unit(path: &str) -> Result<String, String> {
    if path.ends_with(".rcgu.o") {
        Ok(path.to_owned())
    } else {
        Err("a direct input other than a codegen unit came or went".into())
    }
}

/// The inputs that are gone, which only codegen units may be, and in `plan` what has to be written into
/// the cache for the names of the others to follow.
fn followed(
    loaded: &Loaded<'_>,
    old: &[&str],
    fates: &FxHashMap<&str, Option<&str>>,
    plan: CacheRenamePlan,
) -> Result<(Vec<String>, CacheRenamePlan), String> {
    let mut removed = Vec::new();
    let mut plan = plan;
    for &old in old {
        match fates.get(old) {
            Some(&Some(new)) => plan = rename_record(loaded, old, new, plan)?,
            Some(None) => removed.push(unit(old)?),
            None => {}
        }
    }
    Ok((removed, plan))
}

#[inline(always)]
fn rename_record(
    loaded: &Loaded<'_>,
    old: &str,
    new: &str,
    mut plan: CacheRenamePlan,
) -> Result<CacheRenamePlan, String> {
    plan.renamed.push((old.to_owned(), new.to_owned()));
    if let Some(entry) = loaded.index.get(old.as_bytes()) {
        if entry.path_len != new.len() {
            return Err("a renamed input's cache record cannot follow it".into());
        }
        plan.writes.push((entry.path_off, new.to_owned()));
        plan.key_checks.push(loaded.renamed_key_check(entry, old.as_bytes(), new.as_bytes()).ok_or(CACHE)?);
    }
    Ok(plan)
}

/// The proof of the inputs that are left. Its refusals have names in the relink's statistics.
fn proved(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    inputs: InputManifest<'_>,
) -> Result<(CacheUpdatePlan, Vec<ChangedInput>), String> {
    bald_fast_relink_cache::foreign_relink_manifest(par, cache, inputs).map_err(|miss| format!("{miss:?}"))
}

/// The units that came are read, hashed and checked stable each: a
/// dev edit that repartitions a crate brings tens of them, which the
/// link's pool reads at once.
fn read_all(par: &bald_par::Par, added: &[String]) -> Result<Vec<ChangedInput>, String> {
    if added.len() > 1 && rayon::current_thread_index().is_some() {
        use rayon::prelude::*;
        par.iter(added).map(read).collect()
    } else {
        added.iter().map(read).collect()
    }
}

fn read(path: &String) -> Result<ChangedInput, String> {
    let source = bald_input_cache_manifest::read(path).ok_or_else(|| format!("{path} changed while it was read"))?;
    let (time, content_hash) = (source.note.time, source.note.content_hash);
    // The patch borrows its objects' bytes for the rest of the process.
    let source: &'static bald_input_cache_manifest::Source = Box::leak(Box::new(source));
    Ok(ChangedInput {
        path: path.clone(),
        cache_path: path.clone(),
        data: source.bytes(),
        content_hash,
        verified_time: Some(time),
        read_time: Some(time),
        fields: None,
    })
}

/// Each of `paths` by its stable name (`names`, in the same order), unless two have one.
#[inline(always)]
fn by_name<N: Copy + Eq + std::hash::Hash, P: Copy>(paths: &[P], names: &[N]) -> Option<FxHashMap<N, P>> {
    let mut named = FxHashMap::default();
    named.reserve(paths.len());
    for (index, &path) in paths.iter().enumerate() {
        if named.insert(names[index], path).is_some() {
            return None;
        }
    }
    Some(named)
}

/// Allow retained inputs that changed order only as rustc reorders its
/// rlibs: all between the first and last that moved are rlibs, and no name
/// is defined by two of them, so each resolves as before.
fn reordered_rlibs(old: &[&str], new: &[&str], paths: &FxHashMap<&str, &str>) -> Result<(), String> {
    const MOVED: &str = "retained direct inputs changed order";
    if old.len() != new.len() {
        return Err(MOVED.into());
    }
    let start = alike(old, new);
    let end = old.len() - alike_at_end(old, new, start);
    if !rlibs(&old[start..end]) || !rlibs(&new[start..end]) {
        return Err(MOVED.into());
    }
    let mut defined = FxHashSet::default();
    let mut ordered = FxHashSet::default();
    for index in start..end {
        let Contents { symbols, sections } = located(new, index, paths)?;
        if !apart(&mut defined, symbols) {
            return Err("rlibs that changed order define a name alike".into());
        }
        // Their initializers and `__start_` sets would change order too.
        if !apart(&mut ordered, sections) {
            return Err("rlibs that changed order add to one ordered section".into());
        }
    }
    Ok(())
}

fn located(names: &[&str], index: usize, paths: &FxHashMap<&str, &str>) -> Result<Contents, String> {
    contents(paths.get(names[index]).ok_or("a reordered rlib is not an input")?)
}

/// How many of the first names of both lists, of one length, are the same.
fn alike(old: &[&str], new: &[&str]) -> usize {
    let mut count = 0;
    while count < old.len() && old[count] == new[count] {
        count += 1;
    }
    count
}

/// The same for the last ones, without the first `start`.
fn alike_at_end(old: &[&str], new: &[&str], start: usize) -> usize {
    let mut count = 0;
    while count < old.len() - start && old[old.len() - 1 - count] == new[old.len() - 1 - count] {
        count += 1;
    }
    count
}

fn rlibs(names: &[&str]) -> bool {
    names.iter().all(|name| name.ends_with(".rlib"))
}

/// What of an rlib depends on its place among others.
struct Contents {
    symbols: Vec<Vec<u8>>,
    sections: Vec<Vec<u8>>,
}

fn contents(path: &str) -> Result<Contents, String> {
    let unread = || format!("{path} cannot be read");
    let file = std::fs::File::open(path).map_err(|_| unread())?;
    // SAFETY: a read-only view of an input, dropped before the patch.
    let bytes = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| unread())?;
    let symbols = bald_ar::gnu_symbols(&bytes).ok_or_else(|| format!("{path} has no symbol map"))?;
    let symbols: FxHashSet<&[u8]> = symbols.map(|(symbol, _)| symbol).collect();
    let sections = order::ordered_sections(&bytes).ok_or_else(unread)?;
    Ok(Contents { symbols: symbols.into_iter().map(<[u8]>::to_vec).collect(), sections })
}

/// Add `items`, which are all different, to those `seen`, and say whether none was there.
fn apart(seen: &mut FxHashSet<Vec<u8>>, items: Vec<Vec<u8>>) -> bool {
    let mut apart = true;
    for item in items {
        apart &= seen.insert(item);
    }
    apart
}

/// Commit `changes`, whose output the patch rewrote at `dirty`: the cache's
/// input manifest is rebuilt for this link's inputs, and its records follow
/// the inputs rustc moved. A torn commit leaves a cache the next link
/// rejects.
pub fn commit(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    changes: &ForeignChanges,
    churn: &Churn,
    dirty: &[std::ops::Range<usize>],
) {
    commit_state(par, cache, changes, churn, dirty, None);
}

fn commit_state(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    changes: &ForeignChanges,
    churn: &Churn,
    dirty: &[std::ops::Range<usize>],
    revision: Option<std::num::NonZeroU128>,
) {
    bald_input_cache_state::mark_fast_relink_committed(cache);
    let (Some(out), Some(rename)) = (cache.output_path(), &changes.cache.rename) else {
        return;
    };
    let added: FxHashSet<&str> = churn.added.iter().map(String::as_str).collect();
    let time = |at: usize, time: NoteTime| {
        [(at, time.mtime_ns.to_le_bytes().to_vec()), (note_stamp_field_offset(at), time.stamp.to_le_bytes().to_vec())]
    };
    let mut notes = Vec::new();
    let mut extra = Vec::new();
    for input in &changes.files {
        let size = input.data.len() as u64;
        if added.contains(input.path.as_str()) {
            let Some(time) = input.verified_time else {
                return;
            };
            extra.push(bald_input_cache_manifest::Note {
                path: input.path.clone(),
                size,
                time,
                content_hash: input.content_hash,
            });
            continue;
        }
        let Some(fields) = input.fields else { return };
        notes.push((fields.size(), size.to_le_bytes().to_vec()));
        notes.push((fields.hash(), input.content_hash.to_le_bytes().to_vec()));
        if let Some(verified) = input.verified_time {
            notes.extend(time(fields.mtime(), verified));
        }
    }
    let mut entries = Vec::new();
    for repair in &changes.cache.repairs {
        let Some(verified) = repair.verified_time else {
            continue;
        };
        notes.extend(time(repair.note_mtime_off, verified));
        if let Some(at) = repair.entry_mtime_off {
            entries.push((at, verified.mtime_ns.to_le_bytes().to_vec()));
            let stamp = CacheEntryRecord::stamp_field_offset(at);
            entries.push((stamp, verified.stamp.to_le_bytes().to_vec()));
        }
    }
    let direct: Vec<&str> = churn.direct.iter().map(String::as_str).collect();
    let removed: Vec<String> = (churn.removed.iter()).map(|path| stable_input_name(path).into_owned()).collect();
    let Some(manifest) = bald_input_cache_manifest::prepare(cache.read(), &notes, &direct, &removed, &extra) else {
        return;
    };
    let Some(tx) = Transaction::open(cache)
        .and_then(Transaction::disown)
        .and_then(|tx| tx.prepare_churn_with_state(&manifest, rename, &entries, revision))
    else {
        return;
    };
    if let Some(digests) = bald_input_cache_state::output_digests(cache.read()) {
        digests.note_patched(par, out, dirty);
    }
    bald_input_cache_store::settle_output_best_effort(cache);
    tx.seal(par, out, None);
}

pub fn commit_changes_with_state(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    changes: &ForeignChanges,
    dirty: &[std::ops::Range<usize>],
    revision: Option<std::num::NonZeroU128>,
) {
    match &changes.churn {
        Some(churn) => commit_state(par, cache, changes, churn, dirty, revision),
        None => bald_fast_relink_commit::commit_foreign_state(par, cache, changes, dirty, revision),
    }
}
