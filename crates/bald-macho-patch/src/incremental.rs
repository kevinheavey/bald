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

/// The state's object names, or its bytes, read once the proof holds: the
/// whole file is checksummed, which took typst's resting links 16 ms.
enum Names<'a, 's> {
    Read(&'a ObjectNames<'s>),
    Mapped(&'s [u8]),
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
    let read;
    let state = match names {
        Names::Read(state) => state,
        Names::Mapped(bytes) => {
            read = ObjectNames::read(bytes)?;
            &read
        }
    };
    // Atom coordinates in the state stay identical only when the ordinary
    // proof preserved the complete input and output structure. Objects
    // keep their names but for renames, which keep their lengths: rustc's
    // codegen units, renamed each session, and their archives.
    if plan.patch().snapshot.uuid != state.uuid {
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
    let renamed: rustc_hash::FxHashMap<String, String> =
        (state.names.iter()).filter_map(|&name| Some((name.to_owned(), rename(name)?))).collect();
    // The state is renamed in place, after the link: it is large.
    if renamed.iter().any(|(old, new)| old.len() != new.len()) {
        return None;
    }
    let (old_uuid, uuid) = (state.uuid, plan.patch().uuid);
    let result = commit(par, request, changes, plan);
    if result.is_ok() {
        let (output, cache) = (request.output.to_owned(), cache.to_owned());
        let state_path = bald_macho_incr_state::path_beside(&cache);
        request.context.defer(move |par, context| {
            bald_output_clone::cleanup::with_retention(
                par,
                context.mac_cleanup_executor(),
                |par| bald_output_retain::retain(par, &output, &cache),
                |par| {
                    // Only the UUID, renamed names and the checksum change:
                    // write those blocks of a clone of the state.
                    let written = bald_input_cache_io::read_regular(&state_path).ok().is_some_and(|bytes| {
                        let next = StateView::parse(par, &bytes)
                            .filter(|state| state.uuid == old_uuid)
                            .and_then(|state| state.encode_renamed(par, uuid, |name| renamed.get(name).cloned()));
                        next.is_some_and(|next| bald_output_clone::replace_changed(&state_path, &bytes, &next).is_ok())
                    });
                    if !written {
                        let _ = std::fs::remove_file(&state_path);
                    }
                },
            );
        });
    }
    Some(result)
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
    let Some(bytes) = map.as_deref() else {
        return crate::patch::patch(par, request, changes);
    };
    // A proof that declined declines again: only a state that describes
    // another image, or renames that change a name's length, leave it to
    // the plain patch. Proving twice took typst's resting links 13 ms.
    let mut proved = None;
    match patch_with(par, request, changes, Names::Mapped(bytes), &mut None, &mut proved) {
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
