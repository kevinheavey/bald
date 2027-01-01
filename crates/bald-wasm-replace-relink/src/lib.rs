//! Where a WebAssembly link tries a re-placing patch (`bald_wasm_replace`),
//! and how it records what one needs and commits one.
mod inputs;
mod members;

use bald_wasm_replace_state::State;
use hashbrown::HashSet;
use std::io::Write as _;

/// Re-place the codegen units rustc moved, when the proof refused for
/// them alone; whether it did. Every `--incremental` link leaves its churn
/// record (`bald_elf_replace_churn`) for the next.
pub fn after_churn<'a>(
    par: &bald_par::Par,
    cache: bald_input_cache_state::CacheCommit<'_>,
    opts: &bald_wasm_options::Options,
    verdict: &bald_fast_relink_plan::ForeignVerdict,
    current: &dyn Fn() -> Vec<&'a str>,
) -> bool {
    let previous = opts.incremental.then(|| bald_elf_replace_churn::exchange(cache.read())).flatten();
    use bald_fast_relink_plan::FastRelinkMiss::{CommandChanged, ManifestRejected};
    let churned = matches!(verdict, bald_fast_relink_plan::ForeignVerdict::Full(CommandChanged | ManifestRejected));
    if !churned || !opts.incremental {
        return false;
    }
    let replaced = bald_elf_replace_churn::churned_paths(par, cache.read(), previous, current())
        .and_then(|changes| relink(par, cache, opts, &changes));
    report(cache, opts, replaced)
}

/// Re-place changed inputs an in-place patch declined, of any compiler:
/// whether it did. The in-place patch, tried first, leaves the image a full
/// link writes; a re-place leaves one that behaves the same.
pub fn after_decline(
    par: &bald_par::Par,
    cache: bald_input_cache_state::CacheCommit<'_>,
    opts: &bald_wasm_options::Options,
    changes: &bald_fast_relink_plan::ForeignChanges,
) -> bool {
    opts.incremental && report(cache, opts, relink(par, cache, opts, changes))
}

fn report(
    cache: bald_input_cache_state::CacheCommit<'_>,
    opts: &bald_wasm_options::Options,
    result: Result<(), String>,
) -> bool {
    match result {
        Ok(()) => {
            bald_wasm_cache_policy::patched(cache);
            true
        }
        Err(why) => {
            bald_wasm_cache_policy::refused(cache);
            if opts.stats {
                let _ = writeln!(std::io::stderr(), "bald: re-place declined: {why}");
            }
            false
        }
    }
}

/// Where a full link put each input, where its data ends and where room
/// after it must stop, what keeps each import live and where the strings are.
pub type Recorded = (Vec<bald_wasm_incr_snapshot::record::Placed>, (u64, u64), bald_wasm_replace_state::Facts);

/// After a full link's cache is stored: the snapshot an in-place patch
/// starts from and the state a re-placing one does, from where the link put
/// each input (`placed`), where its data ends and where room after it must
/// stop; or neither, since an old
/// one describes another output. `mapped` are the inputs read through live
/// mappings, with the size and time they were opened at.
pub fn record(
    opts: &bald_wasm_options::Options,
    cache_path: &std::path::Path,
    files: &[bald_wasm_incr_snapshot::record::InputFile<'_>],
    placed: Option<Recorded>,
    mapped: &[(std::path::PathBuf, u64, bald_input_name::NoteTime)],
) {
    let (mut placed, room, facts) = match placed {
        Some((placed, room, facts)) => (Some(placed), room, facts),
        None => (None, (0, 0), Default::default()),
    };
    let path = bald_wasm_incr_snapshot::path_beside(cache_path);
    // Each member's bytes say whether a rebuilt archive's has changed.
    let mut bytes = hashbrown::HashMap::new();
    for file in files {
        if let bald_wasm_incr_snapshot::record::InputKind::Archive(members) = &file.kind {
            bytes.extend(members.iter().copied());
        }
    }
    let take = |p: &mut bald_wasm_incr_snapshot::record::Placed| {
        let object = p.replace.take()?;
        let content = bytes.get(p.name.as_str()).map_or(0, |b| bald_wasm_replace_state::member_content(b));
        Some((p.name.clone(), bald_wasm_replace_state::Object { content, ..object }))
    };
    // Absent where the image keeps no room: no re-placing patch would read it.
    let replace = placed.as_mut().and_then(|placed| {
        let mut objects = placed.iter_mut().map(take).collect::<Option<Vec<_>>>()?;
        // Only the members' left-out definitions that another input uses.
        let keep: Vec<Vec<bool>> = {
            let uses = objects.iter().flat_map(|(_, o)| o.uses.iter().map(String::as_str));
            let uses: hashbrown::HashSet<&str> = uses.collect();
            objects.iter().map(|(_, o)| o.bound.iter().map(|name| uses.contains(name.as_str())).collect()).collect()
        };
        for ((_, o), keep) in objects.iter_mut().zip(keep) {
            let mut keep = keep.into_iter();
            o.bound.retain(|_| keep.next().unwrap_or(false));
        }
        Some(objects)
    });
    let saved = placed.and_then(|placed| {
        bald_wasm_incr_snapshot::record::record_output(&opts.module.output, files, placed)?.save(&path).ok()
    });
    if saved.is_none() {
        let _ = std::fs::remove_file(&path);
    }
    // With no room in memory, none is free: new data declines the patch.
    let room = if opts.reserves_memory_room() { Some(room) } else { None };
    let layout = (opts.module.global_base, opts.module.stack_first.then_some(opts.module.stack_size), room);
    let replace = replace.filter(|_| saved.is_some());
    bald_wasm_replace_state::record(&opts.module.output, cache_path, replace, facts, layout);
    // The members are hashed here, after the output was written: those of an
    // archive rewritten in place meanwhile hash as bytes the output does not
    // have, and the next link would find nothing to patch.
    if mapped.iter().any(|(input, size, time)| {
        bald_input_cache_io::time_now(input, *size) != Some(*time) && !bald_input_cache_io::vanished(input)
    }) {
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(bald_wasm_replace_state::State::path(cache_path));
    }
}

/// Re-place `changes` into the output, or say why the link runs in full;
/// A patch may pull unused definitions from the other inputs. Nothing is
/// written unless the whole patch is planned.
fn relink(
    par: &bald_par::Par,
    cache: bald_input_cache_state::CacheCommit<'_>,
    opts: &bald_wasm_options::Options,
    changes: &bald_fast_relink_plan::ForeignChanges,
) -> Result<(), String> {
    if !opts.reserves_room() {
        return Err("the image keeps no room".into());
    }
    // A re-place binds by the inputs' names, which --wrap renames.
    if !opts.wrap.is_empty() {
        return Err("--wrap renames the symbols a re-place binds by name".into());
    }
    let cache_path = cache.cache_path().ok_or("no relink cache")?;
    let mut state = State::load(cache_path).ok_or("no re-place state")?;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&opts.module.output)
        .map_err(|_| String::from("the output cannot be opened"))?;
    let (_, identity) = bald_input_cache_io::stat_path(&opts.module.output).ok_or("the output cannot be read")?;
    // rustc deletes its output before each link; the proof put the kept
    // copy back, the cached output's bytes, as a new file with the times
    // the state recorded.
    if (identity.size, identity.mtime_ns) != state.output {
        return Err("the re-place state describes another output".into());
    }
    let added: HashSet<&str> = changes.churn.iter().flat_map(|c| &c.added).map(String::as_str).collect();
    let stable = |path: &str| bald_input_name::stable_input_name(path).into_owned();
    let mut replaced: Vec<String> = changes.churn.iter().flat_map(|c| &c.removed).map(|p| stable(p)).collect();
    // A rebuilt archive's members whose bytes changed take the places of
    // those the link had of their names.
    let keys = members::recorded(&state);
    let mut rebuilt = members::Rebuilt::default();
    let (archives, files): (Vec<_>, Vec<_>) =
        changes.files.iter().partition(|f| f.data.starts_with(bald_ar::ARCHIVE_MAGIC));
    for f in archives {
        // Every member of a whole archive is linked, used or not.
        if opts.inputs.iter().any(|(path, whole)| *whole && path.as_os_str() == f.path.as_str()) {
            return Err(format!("{} is linked whole", f.path));
        }
        if f.path != f.cache_path {
            return Err(format!("{} moved", f.path));
        }
        rebuilt.add(&state, &keys, (&f.path, f.data))?;
    }
    replaced.extend(files.iter().filter(|f| !added.contains(f.path.as_str())).map(|f| stable(&f.cache_path)));
    replaced.extend(std::mem::take(&mut rebuilt.replaced));
    let replaced: HashSet<&str> = replaced.iter().map(String::as_str).collect();
    rebuilt.check(opts, &state, &replaced)?;
    let mut inputs: Vec<(String, &[u8])> = files.iter().map(|f| (f.path.clone(), f.data)).collect();
    inputs.append(&mut rebuilt.inputs);
    // Through a descriptor that cannot write: macOS gives a file new times
    // when a shared view made through one that can is unmapped, and the next
    // link would not know the output of a re-place declined below.
    let view = std::fs::File::open(&opts.module.output).map_err(|_| String::from("the output cannot be opened"))?;
    // SAFETY: a read-only view of the output this process alone writes,
    // dropped before the patch is written.
    let image = unsafe { memmap2::Mmap::map(&view) }.map_err(|_| String::from("the output cannot be mapped"))?;
    // Unchanged inputs, mapped once a patch needs one.
    let link_inputs = inputs::LinkInputs::new(opts);
    let recorded = |unique: &str| match keys.get(&members::key(unique)?)? {
        &Some(o) => Some(state.objects[o].name.clone()),
        None => None,
    };
    let pulls = inputs::Pulls::new(&link_inputs, &recorded);
    let planned = bald_wasm_replace::plan::plan(opts, &image, &state, &replaced, &inputs, &pulls)?;
    drop((image, view, pulls));
    let (mut file, mut writes) = (file, planned.writes);
    // The ID hashes the image as re-placed, as a fresh link's would.
    if let Some(id) = &opts.build_id {
        bald_wasm_incr::build_id::refresh(id, &mut file, &mut writes, planned.size)?;
    }
    // The state is saved only after the output and cache are committed: a
    // link stopped in between must leave none, or the next would trust
    // this state to describe the image it is about to write.
    let _ = std::fs::remove_file(State::path(cache_path));
    // Staged and stamped as an in-place patch is.
    bald_wasm_incr::write_staged(par, cache, &opts.module.output, file, &writes, planned.size)?;
    let dirty: Vec<_> = (writes.iter()).map(|(at, bytes)| *at as usize..*at as usize + bytes.len()).collect();
    match &changes.churn {
        Some(churn) => bald_elf_replace_churn::commit(par, cache, changes, churn, &dirty),
        None => bald_fast_relink_commit::commit_foreign(par, cache, changes, &dirty),
    }
    // The in-place patch's snapshot describes the image before this one.
    let _ = std::fs::remove_file(bald_wasm_incr_snapshot::path_beside(cache_path));
    state = planned.state;
    rebuilt.bind(&mut state);
    // Members of the rebuilt archives are known by their bytes from now.
    for object in &mut state.objects {
        if let Some(&hash) = members::key(&object.name).and_then(|key| rebuilt.contents.get(&key)) {
            object.content = hash;
        }
    }
    match bald_input_cache_io::stat_path(&opts.module.output) {
        Some((_, identity)) => {
            state.output = (identity.size, identity.mtime_ns);
            // Saved once the build is released (`settle`): the cache's lock,
            // held to the end, keeps the next link waiting for it.
            let pending = Some((cache_path.to_owned(), state));
            PENDING.with(|slot| *slot = pending);
        }
        None => {
            let _ = std::fs::remove_file(State::path(cache_path));
        }
    }
    Ok(())
}

/// The state a re-placing patch left, to save after the build is released.
static PENDING: bald_par::Mutex<Option<(std::path::PathBuf, State)>> = bald_par::Mutex::new(None);

/// Save the state a re-placing patch in this process left, if any: saving
/// it is a large share of a patch's time.
pub fn settle() {
    if let Some((cache, state)) = PENDING.with(Option::take) {
        state.save(&cache);
    }
}
