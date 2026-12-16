//! A relink whose command line differs from the cached link's only in
//! rustc's codegen-unit objects: rustc gives a
//! binary crate's items to codegen units as it sees fit, and passes each as
//! a direct input. The rest of the command line is proved unchanged by a
//! hash that leaves those objects out, kept beside the cache; the cache's
//! input manifest is rebuilt for the new set when the patch commits.

use bald_args_common::{Input, InputKind};
use bald_fast_relink_commit::transaction::Transaction;
use bald_fast_relink_plan::input::{FileCheck, InputManifest};
use bald_fast_relink_plan::{CacheRenamePlan, ChangedInput, Churn, ForeignChanges};
use bald_input_cache_format::CacheEntryRecord;
use bald_input_cache_notes::note_stamp_field_offset;
use bald_input_cache_state::{CacheCommit, CacheRead, args_identity};
use bald_input_name::{NoteTime, stable_input_name};
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;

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
    let previous = std::fs::read(&path).ok().and_then(|bytes| {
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
    // An object after an archive or library could resolve against it
    // differently: rustc's units all come before them.
    let mut objects = true;
    for input in inputs {
        let path = match &input.kind {
            InputKind::File(path) if input.direct => path.as_ref(),
            InputKind::File(_)
            | InputKind::NativeFile(_)
            | InputKind::ScriptFile(_)
            | InputKind::Lib(_)
            | InputKind::Framework(_) => "",
        };
        let object = path.ends_with(".o");
        if object && !objects && path.ends_with(".rcgu.o") {
            return Err("a codegen unit follows an archive or library".into());
        }
        objects &= object;
    }
    churned_paths(par, cache, previous, bald_fast_relink_probe::direct_input_paths(inputs).collect())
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
    if args.churn_args_hash() == 0
        || args.rename_args_hash() == 0
        || loaded.recorded_command().strict().is_none_or(|strict| strict.get() != previous.strict)
        || previous.churn != args.churn_args_hash()
    {
        return Err("the command line changed in more than its codegen units".into());
    }
    if cache.chroot().is_some() {
        return Err("a link under a root does not re-place codegen units".into());
    }
    let decoded = loaded.decode_notes().ok_or(CACHE)?;
    let mut cursor = decoded.cursor;
    let mut files = Vec::with_capacity(decoded.counts.notes);
    for _ in 0..decoded.counts.notes {
        let note = cursor.next_note().ok_or(CACHE)?;
        files.push(FileCheck {
            cache_path: note.path,
            path: note.path,
            disk_path: Cow::Borrowed(note.path),
            renamed: false,
            size: note.size,
            mtime_ns: note.mtime_ns,
            stamp: note.stamp,
            chash: note.content_hash,
            fields: (&note).try_into()?,
            path_field_off: note.path_field_offset,
        });
    }
    let (mut misses, mut warnings) = (Vec::new(), Vec::new());
    for _ in 0..decoded.counts.misses {
        let path = cursor.next_path().ok_or(CACHE)?.path;
        if bald_input_cache_notes::environment::is_probe(path) {
            continue;
        }
        if bald_input_cache_notes::null_only::is_marker(path) {
            return Err("the previous link ran LTO, so only an unchanged relink can reuse it".into());
        }
        match bald_input_cache_notes::replayed_warning(path) {
            Some(warning) => warnings.push(warning),
            None => misses.push(Cow::Borrowed(path)),
        }
    }
    let old: Vec<&str> = (0..decoded.counts.direct_inputs)
        .map(|_| cursor.next_path().map(|p| p.path).ok_or(CACHE))
        .collect::<Result<_, _>>()?;
    if !cursor.is_finished() {
        return Err(CACHE.into());
    }
    // Each path's stable name, once: a Rust build's few hundred units are
    // named here for both links.
    let (old_names, now_names): (Vec<Cow<'_, str>>, Vec<Cow<'_, str>>) = (
        old.iter().map(|path| stable_input_name(path)).collect(),
        current.iter().map(|path| stable_input_name(path)).collect(),
    );
    let (was, now) = (by_name(&old, &old_names)?, by_name(&current, &now_names)?);
    let retained_old: Vec<&str> = old_names.iter().map(AsRef::as_ref).filter(|name| now.contains_key(name)).collect();
    let retained_now: Vec<&str> = now_names.iter().map(AsRef::as_ref).filter(|name| was.contains_key(name)).collect();
    if retained_old != retained_now {
        reordered_rlibs(&retained_old, &retained_now, &now)?;
    }
    let unit = |path: &str| path.ends_with(".rcgu.o");
    let removed: Vec<String> = (old.iter().zip(&old_names))
        .filter(|(_, name)| !now.contains_key(name.as_ref()))
        .map(|(path, _)| (*path).to_owned())
        .collect();
    let added: Vec<String> = (current.iter().zip(&now_names))
        .filter(|(_, name)| !was.contains_key(name.as_ref()))
        .map(|(path, _)| (*path).to_owned())
        .collect();
    if !removed.iter().chain(&added).all(|path| unit(path)) {
        return Err("a direct input other than a codegen unit came or went".into());
    }
    // The inputs both links have, where each is now: their cache records
    // move with them.
    let forward: FxHashMap<&str, &str> = (was.iter())
        .filter_map(|(name, &path)| Some((path, *now.get(name)?)))
        .filter(|(old, new)| old != new)
        .collect();
    let mut rename = CacheRenamePlan {
        key_checks: Vec::new(),
        writes: Vec::new(),
        renamed: Vec::new(),
        args_hash: args.args_hash(),
        rename_args_hash: args.rename_args_hash(),
    };
    for (&old, &new) in &forward {
        rename.renamed.push((old.to_owned(), new.to_owned()));
        if let Some(entry) = loaded.index.get(old.as_bytes()) {
            if entry.path_len != new.len() {
                return Err("a renamed input's cache record cannot follow it".into());
            }
            rename.writes.push((entry.path_off, new.to_owned()));
            rename.key_checks.push(loaded.renamed_key_check(entry, old.as_bytes(), new.as_bytes()).ok_or(CACHE)?);
        }
    }
    let gone: FxHashSet<&str> = removed.iter().map(String::as_str).collect();
    files.retain(|file| !gone.contains(file.cache_path));
    for file in &mut files {
        if let Some(&new) = forward.get(file.cache_path) {
            file.path = new;
            file.disk_path = Cow::Borrowed(new);
            file.renamed = true;
        }
    }
    let manifest = InputManifest { files, misses, warnings, rename: Some(rename), null_only: false };
    let (plan, mut files) =
        bald_fast_relink_cache::foreign_relink_manifest(par, cache, manifest).map_err(|miss| format!("{miss:?}"))?;
    // The units that came are read, hashed and checked stable each: a
    // dev edit that repartitions a crate brings tens of them, which the
    // link's pool reads at once.
    let read = |path: &String| -> Result<ChangedInput, String> {
        let source =
            bald_input_cache_manifest::read(path).ok_or_else(|| format!("{path} changed while it was read"))?;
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
    };
    let came: Vec<ChangedInput> = if added.len() > 1 && rayon::current_thread_index().is_some() {
        use rayon::prelude::*;
        par.iter(&added).map(read).collect::<Result<_, _>>()?
    } else {
        added.iter().map(read).collect::<Result<_, _>>()?
    };
    files.extend(came);
    Ok(ForeignChanges {
        cache: plan,
        files,
        churn: Some(Churn { direct: current.iter().map(|&path| path.to_owned()).collect(), removed, added }),
    })
}

/// Each of `paths` by its stable name (`names`, in the same order).
fn by_name<'n, 'p>(paths: &[&'p str], names: &'n [Cow<'_, str>]) -> Result<FxHashMap<&'n str, &'p str>, String> {
    let mut named = FxHashMap::default();
    named.reserve(paths.len());
    for (&path, name) in paths.iter().zip(names) {
        if named.insert(name.as_ref(), path).is_some() {
            return Err("two direct inputs have one name".to_owned());
        }
    }
    Ok(named)
}

/// Allow retained inputs that changed order only as rustc reorders its
/// rlibs: the rest keep theirs, and no name is defined by two of the rlibs
/// between the first and last that moved, so each resolves as before.
fn reordered_rlibs(old: &[&str], new: &[&str], paths: &FxHashMap<&str, &str>) -> Result<(), String> {
    let rlib = |name: &&&str| name.ends_with(".rlib");
    let (others_old, others_new): (Vec<_>, Vec<_>) =
        (old.iter().filter(|n| !rlib(n)).collect(), new.iter().filter(|n| !rlib(n)).collect());
    let (rlibs_old, rlibs_new): (Vec<_>, Vec<_>) =
        (old.iter().filter(rlib).collect(), new.iter().filter(rlib).collect());
    // Other inputs among the rlibs would see them in another order too.
    let first = |names: &[&str]| names.iter().position(|n| n.ends_with(".rlib"));
    let last = |names: &[&str]| names.iter().rposition(|n| n.ends_with(".rlib"));
    let between = |names: &[&str]| match (first(names), last(names)) {
        (Some(a), Some(b)) => names[a..=b].iter().all(|n| n.ends_with(".rlib")),
        _ => true,
    };
    if others_old != others_new || !between(old) || !between(new) {
        return Err("retained direct inputs changed order".into());
    }
    let start = rlibs_old.iter().zip(&rlibs_new).position(|(a, b)| a != b).unwrap_or(0);
    let end =
        rlibs_old.len() - rlibs_old.iter().rev().zip(rlibs_new.iter().rev()).position(|(a, b)| a != b).unwrap_or(0);
    let mut defined: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut ordered: FxHashSet<Vec<u8>> = FxHashSet::default();
    for name in &rlibs_new[start..end.max(start)] {
        let path = paths.get(*name).ok_or("a reordered rlib is not an input")?;
        let file = std::fs::File::open(path).map_err(|_| format!("{path} cannot be read"))?;
        // SAFETY: a read-only view of an input, dropped before the patch.
        let bytes = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| format!("{path} cannot be read"))?;
        let symbols = bald_ar::gnu_symbols(&bytes).ok_or_else(|| format!("{path} has no symbol map"))?;
        let mut own: FxHashSet<&[u8]> = FxHashSet::default();
        for (symbol, _) in symbols {
            if own.insert(symbol) && !defined.insert(symbol.to_vec()) {
                return Err("rlibs that changed order define a name alike".into());
            }
        }
        // Their initializers and `__start_` sets would change order too.
        for section in order::ordered_sections(&bytes).ok_or_else(|| format!("{path} cannot be read"))? {
            if !ordered.insert(section) {
                return Err("rlibs that changed order add to one ordered section".into());
            }
        }
    }
    Ok(())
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
