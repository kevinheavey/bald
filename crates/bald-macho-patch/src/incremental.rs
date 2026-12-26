use crate::patch::{PatchRequest, commit};
use bald_fast_relink_plan::ForeignChanges;
use bald_macho_incr_state::{ObjectNames, StateView};

/// `None` declines without writing: structural edits keep the general placer.
/// Once publication starts, any error is returned to the driver for a full link.
/// `declined` receives the snapshot the proof decoded, unchanged, when it
/// declines before changing it.
pub fn patch(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
    state: &ObjectNames<'_>,
    declined: &mut Option<Box<bald_macho_patch_snapshot::Snapshot>>,
) -> Option<Result<(), String>> {
    patch_with(par, request, changes, Names::Read(state), declined, &mut None)
}

/// As [`patch`], reading object names only if the proof needs to rename them.
/// The caller holds a read lock on the mapped state until this returns.
pub fn patch_mapped(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
    (file, bytes): (&std::fs::File, &[u8]),
    declined: &mut Option<Box<bald_macho_patch_snapshot::Snapshot>>,
) -> Option<Result<(), String>> {
    patch_with(par, request, changes, Names::Mapped(file, bytes), declined, &mut None)
}

enum Names<'a, 's> {
    Read(&'a ObjectNames<'s>),
    Mapped(&'a std::fs::File, &'s [u8]),
}

impl<'s> Names<'_, 's> {
    fn uuid(&self) -> Option<[u8; 16]> {
        match self {
            Self::Read(state) => Some(state.uuid),
            Self::Mapped(_, bytes) => ObjectNames::uuid(bytes),
        }
    }

    fn objects(&self) -> Option<std::borrow::Cow<'_, [&'s str]>> {
        let (file, bytes) = match self {
            Self::Read(state) => return Some(std::borrow::Cow::Borrowed(&state.names)),
            Self::Mapped(file, bytes) => (*file, *bytes),
        };
        // A build can evict both runs. Reading them in bulk beat per-page
        // faults with madvise on macOS (5-6 ms against 9.5 ms).
        let read = |range: Option<(usize, usize)>| {
            if let Some((at, len)) =
                range.filter(|&(at, len)| at.checked_add(len).is_some_and(|end| end <= bytes.len()))
            {
                let mut buffer = vec![0u8; len];
                let _ = bald_macho_incr_image::image::read_exact_at(file, &mut buffer, at as u64);
            }
        };
        read(ObjectNames::records(bytes));
        read(ObjectNames::names_span(bytes));
        Some(std::borrow::Cow::Owned(ObjectNames::read(bytes)?.names))
    }
}

/// [`patch`], noting in `proved` whether the proof held, or why not.
fn patch_with(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
    names: Names<'_, '_>,
    declined: &mut Option<Box<bald_macho_patch_snapshot::Snapshot>>,
    proved: &mut Option<Result<(), String>>,
) -> Option<Result<(), String>> {
    let cache = request.cache.cache_path()?;
    let plan = match bald_macho_patch_proof::prove_or_return::<true, _>(
        par,
        request.context,
        cache,
        request.output,
        changes,
        None,
    ) {
        Ok(plan) => plan,
        Err((reason, snapshot)) => {
            *declined = snapshot;
            *proved = Some(Err(reason));
            return None;
        }
    };
    *proved = Some(Ok(()));
    let old_uuid = names.uuid()?;
    // Atom coordinates in the state stay identical only when the ordinary
    // proof preserved the complete input and output structure. Objects
    // keep their names but for renames, which keep their lengths: rustc's
    // codegen units, renamed each session, and their archives.
    if plan.patch().snapshot.uuid != old_uuid {
        return None;
    }
    let (paths, members) = &plan.patch().renamed;
    let (paths, members) = (by_old(paths), by_old(members));
    let rename = |name: &str| {
        // A member's new name, under its archive's old path; then the path,
        // a whole input's or an archive's before its member.
        let member = members.get(name).copied().unwrap_or(name);
        let path = |path: &str| paths.get(path).copied();
        let moved = path(member).map(str::to_owned).or_else(|| {
            // Either part may hold parentheses.
            (member.match_indices('(')).find_map(|(at, _)| Some(format!("{}{}", path(&member[..at])?, &member[at..])))
        });
        moved.or_else(|| (member != name).then(|| member.to_owned()))
    };
    let renamed: rustc_hash::FxHashMap<String, String> = if paths.is_empty() && members.is_empty() {
        Default::default()
    } else {
        names.objects()?.iter().filter_map(|&name| rename(name).map(|new| (name.to_owned(), new))).collect()
    };
    // The state is renamed in place, after the link: it is large.
    if renamed.iter().any(|(old, new)| old.len() != new.len()) {
        return None;
    }
    let uuid = plan.patch().uuid;
    let result = commit(par, request, changes, plan);
    if result.is_ok() {
        let (output, cache) = (request.output.to_owned(), cache.to_owned());
        let state_path = bald_macho_incr_state::path_beside(&cache);
        let restored = changes.cache.output_restored;
        request.context.defer(move |par, context| {
            bald_output_clone::cleanup::with_retention(
                par,
                context.mac_cleanup_executor(),
                |par| bald_output_retain::retain_relinked::<false>(par, &output, &cache, restored),
                |par| {
                    if refresh(par, &state_path, old_uuid, uuid, &renamed).is_none() {
                        let _ = std::fs::remove_file(&state_path);
                    }
                },
            );
        });
    }
    Some(result)
}

/// Only the UUID, renamed objects and checksum change. Always validate
/// the mapped state under a lock before reusing its bytes.
fn refresh(
    par: &bald_par::Par,
    path: &std::path::Path,
    old_uuid: [u8; 16],
    uuid: [u8; 16],
    renamed: &rustc_hash::FxHashMap<String, String>,
) -> Option<()> {
    if renamed.is_empty()
        && let Some(file) = bald_output_clone::lock_unique(path)
    {
        // SAFETY: this writer holds the exclusive lock through validation
        // and both writes. Release the mapping before changing any bytes.
        let bytes = unsafe { memmap2::Mmap::map(&file) }.ok()?;
        let writes = StateView::restamp(par, &bytes, old_uuid, uuid)?;
        drop(bytes);
        for (at, field) in writes {
            bald_input_cache_io::write_all_at(&file, &field, at).ok()?;
        }
        return Some(());
    }
    let file = bald_input_cache_io::open_regular::<false>(path).ok()?;
    if !bald_output_clone::hold(&file) {
        // Another writer owns the state. Leave its file alone.
        return Some(());
    }
    // SAFETY: the shared lock protects this mapping until replace_mapped
    // drops it. A replacement by rename leaves it intact.
    let bytes = unsafe { memmap2::Mmap::map(&file) }.ok()?;
    let state = StateView::parse(par, &bytes).filter(|state| state.uuid == old_uuid)?;
    let next = if renamed.is_empty() {
        state.encode_with_uuid(par, uuid)
    } else {
        state.encode_renamed(par, uuid, |name| renamed.get(name).cloned())?
    };
    bald_output_clone::replace_mapped(path, file, bytes, &next).ok()
}

/// A patch of a link that is not incremental, as one that rests is. An
/// image still laid out incrementally is patched as [`patch`] does, which
/// keeps its state in step: ruff's next edit, which only the re-placing
/// patch takes, found the state describing another image.
pub fn keeping_state(
    par: &bald_par::Par,
    request: &PatchRequest<'_, '_, '_>,
    changes: &ForeignChanges,
) -> Result<(), String> {
    let file = (request.cache.cache_path().filter(|_| changes.churn.is_none()))
        .and_then(|cache| bald_input_cache_io::open_regular::<false>(&bald_macho_incr_state::path_beside(cache)).ok())
        .filter(bald_output_clone::hold);
    // SAFETY: a read-only view of a state file that is replaced by renaming
    // a new one over it, which leaves this mapping intact, or written in
    // place only once no one holds it, as `file` does until this returns.
    let map = file.as_ref().and_then(|file| unsafe { memmap2::Mmap::map(file) }.ok());
    let Some((file, bytes)) = file.as_ref().zip(map.as_deref()) else {
        return crate::patch::patch(par, request, changes);
    };
    // A proof that declined declines again: only a state that describes
    // another image, or renames that change a name's length, leave it to
    // the plain patch. Proving twice took typst's resting links 13 ms.
    let mut proved = None;
    match patch_with(par, request, changes, Names::Mapped(file, bytes), &mut None, &mut proved) {
        Some(result) => result,
        None => match proved {
            Some(Err(reason)) => Err(reason),
            _ => crate::patch::patch(par, request, changes),
        },
    }
}

/// Each old name's new one: the first pair's, as a search finds it.
fn by_old(pairs: &[(String, String)]) -> rustc_hash::FxHashMap<&str, &str> {
    (pairs.iter()).rev().map(|(old, new)| (old.as_str(), new.as_str())).collect()
}
