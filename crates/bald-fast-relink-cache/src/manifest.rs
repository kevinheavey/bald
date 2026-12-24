use bald_fast_relink_plan::input::{FileCheck, InputManifest};
use bald_fast_relink_plan::{CacheRenamePlan, FastRelinkMiss};
use bald_input_cache_format::Loaded;
use bald_input_cache_format::recorded::RecordedCommand;
use bald_input_cache_notes::{CacheNoteView, CacheNotesCursor};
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
        let (files, plan) = decode_rename(
            loaded,
            files,
            cursor,
            counts.direct_inputs,
            args_hash,
            rename_args_hash,
            current_direct_inputs,
        )?;
        let (misses, plan) = rename_import_lists(plan, misses)?;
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
    let files = files_on_disk(root, files);
    Some(InputManifest { files, misses, warnings, rename, null_only })
}

fn warns_of_renamed(plan: &CacheRenamePlan, warnings: &[&str]) -> bool {
    let file_name = |path: &str| std::path::Path::new(path).file_name()?.to_str().map(str::to_owned);
    (plan.renamed.iter().filter_map(|(old, _)| file_name(old)))
        .any(|old| warnings.iter().any(|warning| warning.contains(old.as_str())))
}

/// `step` taken `count` times from `state`.
#[inline(always)]
fn repeated<S>(count: usize, state: S, step: impl Fn(S) -> Option<S>) -> Option<S> {
    let mut state = state;
    for _ in 0..count {
        state = step(state)?;
    }
    Some(state)
}

/// The first `count` inputs of the cached link under their old names, and what follows them.
fn decode_files(cursor: CacheNotesCursor<'_>, count: usize) -> Option<(Vec<FileCheck<'_>>, CacheNotesCursor<'_>)> {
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
    mut plan: CacheRenamePlan,
    mut misses: Vec<Miss<'link>>,
) -> Option<(Vec<Miss<'link>>, CacheRenamePlan)> {
    let list = |path: &str| Path::new(path).with_extension("imports").into_os_string().into_string().ok();
    let mut lists: rustc_hash::FxHashMap<String, Vec<usize>> = Default::default();
    for (i, (path, _)) in misses.iter().enumerate().filter(|(_, (path, _))| path.ends_with(".imports")) {
        lists.entry(path.clone().into_owned()).or_default().push(i);
    }
    if lists.is_empty() {
        return Some((misses, plan));
    }
    for (old, new) in &plan.renamed {
        let Some(at) = list(old).and_then(|old| lists.get(&old)) else { continue };
        let new = list(new)?;
        for &i in at {
            let (path, field_offset) = &mut misses[i];
            if path.len() != new.len() {
                return None;
            }
            *path = Cow::Owned(new.clone());
            plan.writes.push((*field_offset, new.clone()));
        }
    }
    Some((misses, plan))
}

fn decode_rename<'arg: 'link, 'link>(
    loaded: &Loaded<'link>,
    mut files: Vec<FileCheck<'link>>,
    mut cursor: CacheNotesCursor<'link>,
    direct_count: usize,
    args_hash: NonZeroU64,
    rename_args_hash: NonZeroU64,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
) -> Option<(Vec<FileCheck<'link>>, CacheRenamePlan)> {
    // A relaxed command match is only an invitation to prove a positional
    // rename. Same-length paths let the validated cache be retargeted in
    // place; any count, length, or mapping ambiguity rejects the fast path.
    let mut old_direct = Vec::with_capacity(direct_count);
    for _ in 0..direct_count {
        let path = cursor.next_path()?;
        old_direct.push((path.path, path.field_offset));
    }
    if !cursor.is_finished() {
        return None;
    }

    let current = current_direct_inputs();
    if old_direct.len() != current.len() {
        return None;
    }
    // A path the old list has elsewhere moved rather than was renamed, as
    // rustc's rlibs do when a crate's uses of them change: pairing it by
    // position would give it another input's record. Inputs whose records
    // hash alike can trade places, which no link can observe.
    let was: rustc_hash::FxHashSet<&str> = old_direct.iter().map(|(path, _)| *path).collect();
    let records: rustc_hash::FxHashMap<&str, (u64, u64)> =
        files.iter().map(|check| (check.cache_path, (check.size, check.chash))).collect();
    let alike = |old: &str, new: &str| {
        records.get(old).is_some_and(|&(size, hash)| hash != 0 && records.get(new) == Some(&(size, hash)))
    };
    let mut forward: rustc_hash::FxHashMap<&str, &str> = Default::default();
    let mut reverse: rustc_hash::FxHashMap<&str, &str> = Default::default();
    let mut writes = Vec::new();
    let mut renamed = Vec::new();
    let mut key_checks = Vec::new();
    for ((old, field_offset), &new) in old_direct.iter().zip(&current) {
        if old.len() != new.len()
            || (*old != new && was.contains(new) && !alike(old, new))
            || forward.get(old).is_some_and(|&seen| seen != new)
            || reverse.get(new).is_some_and(|&seen| seen != *old)
        {
            return None;
        }
        // rustc renames every codegen unit's object each session, and may
        // swap one unit for another in the same build: the lists are then as
        // long as each other, but pairing them by position gives every unit
        // after the swap its neighbour's record. Those are not renames.
        if *old != new
            && let (Cow::Owned(old), Cow::Owned(new)) =
                (bald_input_name::stable_input_name(old), bald_input_name::stable_input_name(new))
            && old != new
        {
            return None;
        }
        forward.insert(old, new);
        reverse.insert(new, old);
        if *old != new {
            writes.push((*field_offset, new.to_owned()));
            renamed.push(((*old).to_owned(), new.to_owned()));
        }
    }
    if writes.is_empty() {
        return None;
    }

    for check in &mut files {
        let Some(&new) = forward.get(check.cache_path) else {
            continue;
        };
        if new == check.cache_path {
            continue;
        }
        check.path = new;
        check.renamed = true;
        writes.push((check.path_field_off, new.to_owned()));
        if let Some(entry) = loaded.index.get(check.cache_path.as_bytes()) {
            if entry.path_len != new.len() {
                return None;
            }
            writes.push((entry.path_off, new.to_owned()));
            key_checks.push(loaded.renamed_key_check(entry, check.cache_path.as_bytes(), new.as_bytes())?);
        }
    }
    let plan = CacheRenamePlan {
        key_checks,
        writes,
        renamed,
        args_hash: args_hash.get(),
        rename_args_hash: rename_args_hash.get(),
    };
    Some((files, plan))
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
