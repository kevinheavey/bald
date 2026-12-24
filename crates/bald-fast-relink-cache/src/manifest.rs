use bald_fast_relink_plan::input::{FileCheck, InputManifest};
use bald_fast_relink_plan::{CacheRenamePlan, FastRelinkMiss};
use bald_input_cache_format::Loaded;
use bald_input_cache_format::recorded::RecordedCommand;
use bald_input_cache_notes::{CacheNoteView, CacheNotesCursor};
use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::num::NonZeroU64;
use std::path::Path;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum CommandMatch {
    Strict,
    Rename { args_hash: NonZeroU64, rename_args_hash: NonZeroU64 },
}

impl CommandMatch {
    pub(super) fn check(recorded: RecordedCommand, strict: u64, rename: u64) -> Result<Self, FastRelinkMiss> {
        if let Some(args_hash) = NonZeroU64::new(strict) {
            if recorded.strict() == Some(args_hash) {
                return Ok(Self::Strict);
            }
            if let Some(rename_args_hash) = NonZeroU64::new(rename)
                && recorded.rename() == Some(rename_args_hash)
            {
                return Ok(Self::Rename { args_hash, rename_args_hash });
            }
        }
        // A link that vetoed the null path stores no strict hash.
        Err(if recorded.strict().is_none() { FastRelinkMiss::NullVetoed } else { FastRelinkMiss::CommandChanged })
    }
}

/// A path that the link looked for in vain, and where the cache has it.
type Miss<'link> = (Cow<'link, str>, usize);

pub(crate) fn decode<'arg: 'link, 'link>(
    loaded: &Loaded<'link>,
    root: Option<&Path>,
    command: CommandMatch,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
) -> Option<InputManifest<'link>> {
    let decoded = loaded.decode_notes()?;
    let counts = decoded.counts;

    // Decode both lists before the filesystem sweep. `fields.mtime()` is the
    // absolute cache-file position used by a later accepted repair plan.
    let (files, cursor) = decode_files(decoded.cursor, counts.notes)?;
    let (Absent { misses, warnings, null_only, names_inputs }, cursor) = decode_absent(cursor, counts.misses)?;

    let (files, misses, rename) = if let CommandMatch::Rename { args_hash, rename_args_hash } = command {
        let (files, mut plan) = decode_rename(
            loaded,
            files,
            cursor,
            counts.direct_inputs,
            args_hash,
            rename_args_hash,
            current_direct_inputs,
        )?;
        let misses = rename_import_lists(&plan.renamed, misses, &mut plan.writes)?;
        (files, misses, Some(plan))
    } else {
        (files, misses, None)
    };
    let misses = misses_on_disk(root, misses);
    // A reused link repeats its warnings verbatim, and one about an input
    // (`>>> a.o:(main)`) names it as it was: renamed, it would name a file
    // this link did not read. Warnings about inputs that kept their names
    // still hold (rustc renames its codegen units each build, beside rlibs
    // that warn of their deployment target).
    if let Some(plan) = &rename
        && names_inputs
        && warns_of_renamed(plan, &warnings)
    {
        return None;
    }
    // Without a root directory each check already has its path as the one on disk.
    let files = if root.is_some() { files_on_disk(root, files) } else { files };
    Some(InputManifest { files, misses, warnings, rename, null_only })
}

fn warns_of_renamed(plan: &CacheRenamePlan, warnings: &[&str]) -> bool {
    let file_name = |path: &str| std::path::Path::new(path).file_name()?.to_str().map(str::to_owned);
    (plan.renamed.iter().filter_map(|(old, _)| file_name(old)))
        .any(|old| warnings.iter().any(|warning| warning.contains(old.as_str())))
}

/// `step` taken `count` times from `state`.
#[inline(always)]
pub fn repeated<S>(count: usize, state: S, step: impl Fn(S) -> Option<S>) -> Option<S> {
    let mut state = state;
    for _ in 0..count {
        state = step(state)?;
    }
    Some(state)
}

/// The first `count` inputs of the cached link under their old names, and what follows them.
pub fn decode_files(cursor: CacheNotesCursor<'_>, count: usize) -> Option<(Vec<FileCheck<'_>>, CacheNotesCursor<'_>)> {
    repeated(count, (Vec::with_capacity(count), cursor), |(mut files, mut cursor)| {
        files.push(file_check(&cursor.next_note()?)?);
        Some((files, cursor))
    })
}

fn file_check<'link>(note: &CacheNoteView<'link>) -> Option<FileCheck<'link>> {
    Some(FileCheck {
        cache_path: note.path,
        path: note.path,
        disk_path: Cow::Borrowed(note.path),
        renamed: false,
        size: note.size,
        mtime_ns: note.mtime_ns,
        stamp: note.stamp,
        chash: note.content_hash,
        fields: note.try_into().ok()?,
        path_field_off: note.path_field_offset,
    })
}

/// What the cached link looked for in vain, and what is kept beside those paths.
struct Absent<'link> {
    misses: Vec<Miss<'link>>,
    warnings: Vec<&'link str>,
    null_only: bool,
    /// A warning names an input.
    names_inputs: bool,
}

fn decode_absent(cursor: CacheNotesCursor<'_>, count: usize) -> Option<(Absent<'_>, CacheNotesCursor<'_>)> {
    let absent =
        Absent { misses: Vec::with_capacity(count), warnings: Vec::new(), null_only: false, names_inputs: false };
    repeated(count, (absent, cursor), |(absent, mut cursor)| {
        let record = cursor.next_path()?;
        Some((absent.with(record.path, record.field_offset), cursor))
    })
}

impl<'link> Absent<'link> {
    #[inline(always)]
    fn with(mut self, path: &'link str, field_offset: usize) -> Self {
        if bald_input_cache_notes::environment::is_probe(path) {
            return self;
        }
        if bald_input_cache_notes::null_only::is_reserved(path) {
            self.null_only |= bald_input_cache_notes::null_only::is_marker(path);
            return self;
        }
        match bald_input_cache_notes::diagnostic(path) {
            Some((warning, dependency)) => {
                self.warnings.push(warning);
                self.names_inputs |= !matches!(dependency, bald_args_diagnostics::WarningDependency::Command);
            }
            None => self.misses.push((Cow::Borrowed(path), field_offset)),
        }
        self
    }
}

fn misses_on_disk<'link>(root: Option<&Path>, misses: Vec<Miss<'link>>) -> Vec<Cow<'link, str>> {
    (misses.into_iter())
        .map(|(path, _)| match path {
            Cow::Borrowed(path) => disk_path(root, path),
            Cow::Owned(path) => Cow::Owned(disk_path(root, &path).into_owned()),
        })
        .collect()
}

fn files_on_disk<'link>(root: Option<&Path>, files: Vec<FileCheck<'link>>) -> Vec<FileCheck<'link>> {
    files.into_iter().map(|file| FileCheck { disk_path: disk_path(root, file.path), ..file }).collect()
}

/// A WebAssembly link looks for a stub list beside each archive, by the
/// archive's name: where it found none, a renamed archive must have none
/// beside its new name, now and in later links.
fn rename_import_lists<'link>(
    renamed: &[(String, String)],
    mut misses: Vec<Miss<'link>>,
    writes: &mut Vec<(usize, String)>,
) -> Option<Vec<Miss<'link>>> {
    let list = |path: &str| Path::new(path).with_extension("imports").into_os_string().into_string().ok();
    let mut lists: FxHashMap<String, Vec<usize>> = Default::default();
    for (i, (path, _)) in misses.iter().enumerate().filter(|(_, (path, _))| path.ends_with(".imports")) {
        lists.entry(path.clone().into_owned()).or_default().push(i);
    }
    if lists.is_empty() {
        return Some(misses);
    }
    for (old, new) in renamed {
        let Some(at) = list(old).and_then(|old| lists.get(&old)) else { continue };
        let new = list(new)?;
        for &i in at {
            let (path, field_offset) = &mut misses[i];
            if path.len() != new.len() {
                return None;
            }
            *path = Cow::Owned(new.clone());
            writes.push((*field_offset, new.clone()));
        }
    }
    Some(misses)
}

fn decode_rename<'arg: 'link, 'link>(
    loaded: &Loaded<'link>,
    files: Vec<FileCheck<'link>>,
    cursor: CacheNotesCursor<'link>,
    direct_count: usize,
    args_hash: NonZeroU64,
    rename_args_hash: NonZeroU64,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
) -> Option<(Vec<FileCheck<'link>>, CacheRenamePlan)> {
    // A relaxed command match is only an invitation to prove a positional
    // rename. Same-length paths let the validated cache be retargeted in
    // place; any count, length, or mapping ambiguity rejects the fast path.
    let old = decode_direct(cursor, direct_count)?;
    let new = current_direct_inputs();
    if old.len() != new.len() {
        return None;
    }
    let forward = paired_paths(&files, &old, &new)?;
    let files = moved(files, &forward);
    let plan = CacheRenamePlan {
        key_checks: Vec::new(),
        writes: Vec::new(),
        renamed: Vec::new(),
        args_hash: args_hash.get(),
        rename_args_hash: rename_args_hash.get(),
    };
    let plan = rename_records(loaded, &files, &old, &new, plan)?;
    Some((files, plan))
}

/// The inputs that the cached link's command named, and where the cache has them. Nothing follows.
fn decode_direct(cursor: CacheNotesCursor<'_>, count: usize) -> Option<Vec<(&str, usize)>> {
    let (old, cursor) = repeated(count, (Vec::with_capacity(count), cursor), |(mut old, mut cursor)| {
        let path = cursor.next_path()?;
        old.push((path.path, path.field_offset));
        Some((old, cursor))
    })?;
    if cursor.is_finished() { Some(old) } else { None }
}

/// [`paired`] for paths, where a new name can follow from the old one.
fn paired_paths<'link>(
    files: &[FileCheck<'link>],
    old: &[(&'link str, usize)],
    new: &[&'link str],
) -> Option<FxHashMap<&'link str, &'link str>> {
    // A path the old list has elsewhere moved rather than was renamed, as
    // rustc's rlibs do when a crate's uses of them change: pairing it by
    // position would give it another input's record. Inputs whose records
    // hash alike can trade places, which no link can observe.
    let was: rustc_hash::FxHashSet<&str> = old.iter().map(|(path, _)| *path).collect();
    let records: FxHashMap<&str, (u64, u64)> =
        files.iter().map(|check| (check.cache_path, (check.size, check.chash))).collect();
    paired(old, new, |old, new| not_renamed(old, new, &was, &records))
}

fn not_renamed(old: &str, new: &str, was: &rustc_hash::FxHashSet<&str>, records: &FxHashMap<&str, (u64, u64)>) -> bool {
    let alike = || records.get(old).is_some_and(|&(size, hash)| hash != 0 && records.get(new) == Some(&(size, hash)));
    old.len() != new.len() || (old != new && was.contains(new) && !alike()) || another_unit(old, new)
}

/// rustc renames every codegen unit's object each session, and may
/// swap one unit for another in the same build: the lists are then as
/// long as each other, but pairing them by position gives every unit
/// after the swap its neighbour's record. Those are not renames.
fn another_unit(old: &str, new: &str) -> bool {
    old != new
        && matches!((bald_input_name::stable_input_name(old), bald_input_name::stable_input_name(new)),
            (Cow::Owned(old), Cow::Owned(new)) if old != new)
}

/// The new name of each old one, by their places. No name may stand for two, in either direction.
#[inline(always)]
fn paired<K: Copy + Eq + std::hash::Hash>(
    old: &[(K, usize)],
    new: &[K],
    refused: impl Fn(K, K) -> bool,
) -> Option<FxHashMap<K, K>> {
    let mut forward = FxHashMap::default();
    let mut reverse = FxHashMap::default();
    for (index, &new) in new.iter().enumerate() {
        let old = old[index].0;
        if refused(old, new) || !agrees(&mut forward, old, new) || !agrees(&mut reverse, new, old) {
            return None;
        }
    }
    Some(forward)
}

/// Let `name` stand for `other`, and say whether it stood for that, or for nothing, before.
#[inline(always)]
fn agrees<K: Copy + Eq + std::hash::Hash>(names: &mut FxHashMap<K, K>, name: K, other: K) -> bool {
    names.insert(name, other).is_none_or(|seen| seen == other)
}

/// The inputs under their new names.
fn moved<'link>(files: Vec<FileCheck<'link>>, forward: &FxHashMap<&'link str, &'link str>) -> Vec<FileCheck<'link>> {
    (files.into_iter())
        .map(|file| match renamed(forward, file.cache_path) {
            Some(path) => FileCheck { path, disk_path: Cow::Borrowed(path), renamed: true, ..file },
            None => file,
        })
        .collect()
}

fn renamed<K: Copy + Eq + std::hash::Hash>(forward: &FxHashMap<K, K>, name: K) -> Option<K> {
    match forward.get(&name) {
        Some(&new) if new == name => None,
        new => new.copied(),
    }
}

/// What became of the `old` inputs that are not where they were: the new path of each, or nothing if
/// it is gone. `names` are their stable names, and `now` has the new paths by theirs.
pub fn fates<K: Copy + Eq + std::hash::Hash, N: Eq + std::hash::Hash>(
    old: &[K],
    names: &[N],
    now: &FxHashMap<N, K>,
) -> FxHashMap<K, Option<K>> {
    let mut fates = FxHashMap::default();
    for (index, &path) in old.iter().enumerate() {
        match now.get(&names[index]) {
            Some(&new) if new == path => {}
            new => {
                fates.insert(path, new.copied());
            }
        }
    }
    fates
}

/// The inputs that are left, under their new names.
pub fn churned<'link>(
    files: Vec<FileCheck<'link>>,
    fates: &FxHashMap<&'link str, Option<&'link str>>,
) -> Vec<FileCheck<'link>> {
    (files.into_iter())
        .filter_map(|file| match fates.get(file.cache_path) {
            Some(None) => None,
            Some(&Some(path)) => Some(FileCheck { path, disk_path: Cow::Borrowed(path), renamed: true, ..file }),
            None => Some(file),
        })
        .collect()
}

/// What has to be written into the cache for the names to follow, if anything was renamed.
fn rename_records(
    loaded: &Loaded<'_>,
    files: &[FileCheck<'_>],
    old: &[(&str, usize)],
    new: &[&str],
    plan: CacheRenamePlan,
) -> Option<CacheRenamePlan> {
    let plan = rename_direct(old, new, plan);
    if plan.writes.is_empty() {
        return None;
    }
    let mut plan = plan;
    for check in files {
        if check.renamed {
            plan = rename_note(loaded, check, plan)?;
        }
    }
    Some(plan)
}

fn rename_direct(old: &[(&str, usize)], new: &[&str], mut plan: CacheRenamePlan) -> CacheRenamePlan {
    for (index, &new) in new.iter().enumerate() {
        let (old, field_offset) = old[index];
        if old == new {
            continue;
        }
        plan.writes.push((field_offset, new.to_owned()));
        plan.renamed.push((old.to_owned(), new.to_owned()));
    }
    plan
}

#[inline(always)]
fn rename_note(loaded: &Loaded<'_>, check: &FileCheck<'_>, mut plan: CacheRenamePlan) -> Option<CacheRenamePlan> {
    let new = check.path;
    plan.writes.push((check.path_field_off, new.to_owned()));
    if let Some(entry) = loaded.index.get(check.cache_path.as_bytes()) {
        if entry.path_len != new.len() {
            return None;
        }
        plan.writes.push((entry.path_off, new.to_owned()));
        plan.key_checks.push(loaded.renamed_key_check(entry, check.cache_path.as_bytes(), new.as_bytes())?);
    }
    Some(plan)
}

pub(super) fn disk_path<'a>(root: Option<&Path>, path: &'a str) -> Cow<'a, str> {
    match bald_chroot::resolve(root, &bald_input_file_name::path(path)) {
        Cow::Borrowed(_) => Cow::Borrowed(path),
        Cow::Owned(path) => Cow::Owned(bald_input_file_name::of_path(&path).into_owned()),
    }
}

#[test]
fn command_identity_requires_a_current_strict_hash_and_prefers_exact_matches() {
    let strict = NonZeroU64::MIN;
    let rename = NonZeroU64::MAX;
    let both = RecordedCommand::Renamable { strict, rename };
    assert_eq!(CommandMatch::check(both, 1, u64::MAX), Ok(CommandMatch::Strict));
    assert_eq!(CommandMatch::check(both, 1, 0), Ok(CommandMatch::Strict));
    for recorded in [both, RecordedCommand::RenameOnly(rename)] {
        assert_eq!(
            CommandMatch::check(recorded, 2, u64::MAX),
            Ok(CommandMatch::Rename { args_hash: NonZeroU64::new(2).unwrap(), rename_args_hash: rename })
        );
    }
    assert_eq!(CommandMatch::check(both, 0, u64::MAX), Err(FastRelinkMiss::CommandChanged));
    assert_eq!(CommandMatch::check(RecordedCommand::Strict(strict), 2, 0), Err(FastRelinkMiss::CommandChanged));
    assert_eq!(CommandMatch::check(RecordedCommand::Unrecorded, 0, 0), Err(FastRelinkMiss::NullVetoed));
    assert_eq!(CommandMatch::check(RecordedCommand::RenameOnly(rename), 0, u64::MAX), Err(FastRelinkMiss::NullVetoed));
}
