use bald_fast_relink_plan::pe::{InPlacePermit, PatchPermission};
use bald_fast_relink_plan::{FastRelinkMiss, FastVerdict};
use bald_input_cache_format::{Generation, PeRevision};
use bald_input_cache_io::stat_path;
use bald_input_cache_state::{CacheCommit, CacheRead, veto_null};
use bald_input_load::InputContext;
use bald_output_side::{SideOutputs, read_bounded, save_bytes};
use bald_pe_driver_types::LinkRequest;
use bald_pe_incr_files::{grow_reserve, mark_hot, patch_path, state_path, uses_paths};
use bald_pe_incremental::incremental;
use bald_pe_relink_artifact::{Proof, Update};
use bald_pe_relink_input::InputBytes;
use std::io::Write as _;
use std::path::{Path, PathBuf};

use bald_pe_driver_relink_commit::{Commit, commit, kept_sides, retain_relinked};
use bald_pe_driver_replace::{Chunks, replace};

/// A changed input as a first attempt read it: identity, bytes, time and
/// content hash.
type Carried = (bald_input_name::MetadataIdentity, InputBytes, bald_input_name::NoteTime, u64);

/// What a first attempt that declined because archive selection changed
/// leaves the retry with that selection, which reads the same inputs: its
/// changed inputs, and the objects it showed unchanged in their bytes. The
/// retry reuses an input only at the same identity and revision, and the
/// proofs only when it reuses every input, whose bytes they point into.
struct Carry {
    revision: PeRevision,
    inputs: std::collections::BTreeMap<String, Carried>,
    proved: std::sync::Arc<bald_pe_incr_expand::Proved>,
    /// The output's chunk hashes, for the output of this identity.
    chunks: Option<(bald_input_name::MetadataIdentity, Chunks)>,
}

static CARRY: bald_par::Mutex<Option<Carry>> = bald_par::Mutex::new(None);

/// The carry, taken.
fn take_carry() -> Option<Carry> {
    CARRY.with(Option::take)
}

/// Attempt the early native route and report whether fresh extraction can help.
pub fn try_relink(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    retry_selection: &mut bool,
) -> Option<bald_error_core::Result<()>> {
    drop(take_carry());
    attempt(par, context, cache, request, timer, None, retry_selection)
}
/// Retry after extraction, without repeating layout or full image emission.
pub fn try_selected(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    selected: bald_pe_incr_selection::Selected,
) -> Option<bald_error_core::Result<()>> {
    let result = attempt(par, context, cache, request, timer, Some(selected), &mut false);
    // A carry this retry did not take holds mapped inputs: release them.
    drop(take_carry());
    result
}
/// Prove all PE side outputs before allowing the shared cache to reuse an image.
fn attempt(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    selected: Option<bald_pe_incr_selection::Selected>,
    retry_selection: &mut bool,
) -> Option<bald_error_core::Result<()>> {
    let stats = request.common.stats;
    if !context.cache_read().is_enabled() {
        return None;
    }
    // Cargo deletes the image and its sides before every link; the shared
    // probe restores the image, and the side-output proof checks the rest.
    // If the link then fails, none of them stays: its build deleted them, and
    // would take them for the new ones.
    if let Some(cache_path) = cache.cache_path() {
        let rollback = cache.read().rollback();
        let mut sides = kept_sides(request);
        sides.retain(|(path, suffix)| bald_output_retain::restore_side(par, rollback, path, cache_path, suffix));
        if !sides.is_empty() && !cfg!(windows) {
            // Not the files the proof names, but intact copies of them.
            adopt_copies(cache.read(), request, &sides);
        }
    }
    let Some(proof) = Proof::read(par, cache.read(), request) else {
        if stats {
            let _ = writeln!(std::io::stderr(), "{}", bald_pe_relink_artifact::declined(cache.read(), request));
        }
        return None;
    };
    // Without the full link's warnings, which a relink prints again, link in full.
    let Some(warned) = cache.cache_path().and_then(bald_pe_relink_warnings::load) else {
        if stats {
            let _ = writeln!(std::io::stderr(), "bald: fast relink declined: no recorded warnings");
        }
        return None;
    };
    let verdict = bald_fast_relink_probe::cached_fast_relink(par, context.cache_read(), &request.common.inputs);
    timer.phase("pe-relink-probe");
    if !request.lld() {
        // The probe has not put back a deleted image if the command changed.
        bald_output_retain::restore_in_link(par, cache.read(), request.output());
        let why = match bald_pe_incr_files::checksum(request.output()) {
            None => Some("the last link's output is gone"),
            Some([0, 0, 0, 0]) => Some("the last output has no checksum"),
            Some(_) => None,
        };
        if let Some(why) = why {
            if stats {
                let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {why}");
            }
            return None;
        }
    }
    // A MinGW patch that keeps being refused is not tried for a while, nor
    // its incremental layout kept while it rests (`bald_elf_replace_spaced`).
    let spaced = (!request.options.lld_link && matches!(verdict, FastVerdict::Full(_)))
        .then(|| bald_elf_replace_spaced::attempt(cache.cache_path()));
    // A changed command line may differ only in rustc's codegen units, which
    // the patch can add and remove. A link map or base file describes the full
    // link's layout, which a patch would move; a null or in-place relink keeps
    // it, and the side-output proof above checked the map is the one it wrote.
    let maps = request.map_files().next().is_some() || request.options.base_file.is_some();
    // A prior CGU birth keeps the cold positional manifest. Its count no
    // longer matches; invite the independent native proof only when the
    // authenticated non-CGU arguments still match exactly.
    let churned_manifest = matches!(verdict, FastVerdict::Full(FastRelinkMiss::ManifestRejected))
        && bald_input_cache_state::args_identity(cache.read()).is_some_and(|args| {
            args.churn_args_hash() != 0
                && bald_pe_incr_files::churn_hash(cache.read())
                    .is_some_and(|hash| hash == args.churn_args_hash().to_le_bytes())
        });
    let permission = verdict.pe_patch_permission(churned_manifest);
    if maps && matches!(verdict, FastVerdict::Full(FastRelinkMiss::CommandChanged)) {
        if stats {
            let _ = writeln!(std::io::stderr(), "bald: incremental patch skipped: a link map was requested");
        }
        return None;
    }
    // A performance decline keeps the full link from replanning. A patch
    // still reads the derived facts it needs, so veto only on falling back.
    let performance =
        matches!(&verdict, FastVerdict::Full(miss) if miss.kind() == bald_relink_reason::Kind::Performance);
    // Stripped companions and IFC type remapping both require a full PDB rebuild.
    // So does an import library that carries whole objects, which may be changed ones.
    // Exact null links still use the input and side-output proofs.
    let carries = request.options.out_implib.is_some() && !request.options.excluded_modules.is_empty();
    if (carries
        || request.options.pdb_stripped.is_some()
        || request.options.ifc_debug_records && request.options.pdb.is_some())
        && (permission.is_some() || matches!(verdict, FastVerdict::Patch(_)))
    {
        if performance {
            bald_input_cache_state::veto_replan(context.cache_read());
        }
        return None;
    }
    if let Some(permission) = permission {
        if !request.section_starts.is_empty() {
            if performance {
                bald_input_cache_state::veto_replan(context.cache_read());
            }
            return None;
        }
        let first = selected.is_none();
        let spaced = match spaced {
            Some(Err(why)) => {
                if stats {
                    let _ = writeln!(std::io::stderr(), "bald: incremental patch skipped: {why}");
                }
                return None;
            }
            spaced => spaced.and_then(Result::ok),
        };
        // These verdicts come before the probe looks at the recorded misses.
        let unswept = matches!(
            verdict,
            FastVerdict::Full(
                FastRelinkMiss::OutputTimesChanged | FastRelinkMiss::ManifestRejected | FastRelinkMiss::CommandChanged
            )
        );
        match patch(par, context, cache, request, timer, &warned, (selected, permission, unswept)) {
            Ok(result) => {
                spaced.into_iter().for_each(|spaced| spaced.ended(result.is_ok()));
                return Some(result);
            }
            Err(miss) => {
                *retry_selection = miss.kind == bald_relink_reason::Kind::Proof
                    && miss.causes().iter().any(|cause| cause.selection_may_change());
                // (A retry with the archives' selection ends the attempt.)
                (spaced.filter(|_| !(first && *retry_selection)).into_iter()).for_each(|spaced| spaced.ended(false));
                // A retry with the archives' selection patches again.
                if (performance || miss.kind == bald_relink_reason::Kind::Performance) && !(first && *retry_selection) {
                    bald_input_cache_state::veto_replan(context.cache_read());
                }
                mark_hot(context, &miss.changed);
                if let Some(section) = miss.causes().into_iter().find_map(|cause| match cause {
                    bald_relink_reason::Cause::ReserveFull(section) => Some(section),
                    bald_relink_reason::Cause::Other
                    | bald_relink_reason::Cause::ArchiveSelectionChanged
                    | bald_relink_reason::Cause::ArchiveMayReselect
                    | bald_relink_reason::Cause::NewImportChangesBuildId
                    | bald_relink_reason::Cause::InputManifest => None,
                }) {
                    grow_reserve(context, section);
                }
                if stats {
                    let _ = writeln!(
                        std::io::stderr(),
                        "bald: incremental patch declined: {}",
                        bald_relink_reason::Decline::new(miss.kind, &miss.reason)
                    );
                }
                return None;
            }
        }
    } else if performance {
        bald_input_cache_state::veto_replan(context.cache_read());
    }
    if !matches!(verdict, FastVerdict::Full(_)) {
        context.record_cached_dependencies();
    }
    let relinked = !matches!(verdict, FastVerdict::Full(_));
    let update =
        if matches!(&verdict, FastVerdict::Null(plan) if plan.rename.is_none()) { Update::Null } else { Update::Image };
    let mut result = bald_fast_relink::complete_fast_relink(
        par,
        cache,
        verdict,
        request.output(),
        request.output_transaction,
        request.diagnostics,
        stats,
        timer,
    );
    if relinked && matches!(result, Some(Ok(()))) {
        let replay = proof.stage(par, request).and_then(|staged| staged.publish(par));
        match replay {
            Err(error) => result = Some(Err(error)),
            Ok(published) => {
                if !published.finish_deferred(context, update) {
                    veto_null(context.cache_recorder());
                }
                if !cfg!(windows)
                    && let Some(cache_path) = cache.cache_path()
                {
                    retain_relinked(par, context, request, cache_path);
                }
            }
        }
    }
    if relinked && matches!(result, Some(Ok(()))) {
        match bald_pe_relink_warnings::refresh_metadata(
            &warned,
            request.options.dependent_load_flags.is_some(),
            [request.options.guard_cf, request.options.guard_longjmp, request.options.guard_ehcont],
            request.output(),
        ) {
            Ok(warnings) => warnings.iter().for_each(|w| request.diagnostics.warn(format_args!("{w}"))),
            Err(error) => result = Some(Err(error.into())),
        }
    }
    result.map(|r| r.map_err(|e| bald_error::categorize(bald_error_core::ErrorKind::Environment, e)))
}

/// Patch the output in place, or say why the link must run in full.
fn patch(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    request: &LinkRequest<'_, '_>,
    timer: &mut bald_timing::Timer,
    warned: &[bald_pe_warning::Warning],
    (selected, permission, unswept): (Option<bald_pe_incr_selection::Selected>, PatchPermission, bool),
) -> Result<bald_error_core::Result<()>, bald_pe_incremental::incremental::Miss> {
    use bald_input_cache_io::read_stable_patch_candidate;
    use bald_input_cache_notes::note_stamp_field_offset;
    use std::collections::BTreeMap;
    const CACHE: &str = "the relink cache is unreadable";
    // These links record no patch state (see bald-pe-driver-finish): a patch
    // would leave the hashed timestamp, checksum or function order stale.
    let options = request.options;
    if options.repro || options.release || !options.order.is_empty() {
        return Err("/brepro, /release and /order links are always full".into());
    }
    // The recorded paths are names under the root. Looked up as they are, they
    // could be other files.
    if cache.read().chroot().is_some() {
        return Err("a PE link under a root is not patched".into());
    }
    let loaded = context.cache_read().loaded().ok_or(CACHE)?;
    let (generation, revision) = loaded.pe_identity();
    let args = bald_input_cache_state::args_identity(context.cache_read()).ok_or(CACHE)?;
    let preserve_geometry = request.map_files().next().is_some() || request.options.base_file.is_some();
    if preserve_geometry && loaded.args_hash != args.args_hash() {
        return Err("a link map requires unchanged input names and arguments".into());
    }
    // rustc deletes the image before every link. The shared proof puts the
    // kept copy back, unless the command line changed first.
    bald_output_retain::restore_in_link(par, cache.read(), request.output());
    // A PE link's rename hash names direct inputs by their stable names.
    // Failing both, the arguments may differ only in rustc's codegen-unit
    // objects, which a re-placing patch adds and removes.
    let mismatched = loaded.args_hash != args.args_hash()
        && (args.rename_args_hash() == 0 || loaded.rename_args_hash != args.rename_args_hash());
    // Whether the arguments are the full link's but for codegen units.
    let churn_matches = args.churn_args_hash() != 0
        && bald_pe_incr_files::churn_hash(context.cache_read())
            .is_some_and(|bytes| bytes == args.churn_args_hash().to_le_bytes());
    if mismatched && !churn_matches {
        return Err("the link's arguments changed".into());
    }
    if request.icf.enabled() {
        return Err("/OPT:ICF links do not patch".into());
    }
    let mut notes = loaded.decode_notes().ok_or(CACHE)?;
    // Whether a note names an input by an old temporary path: the cache
    // then keeps its old strict hash, so the next link matches by stable
    // names and maps each note to its current path.
    let mut renamed = false;
    // A recorded input from rustc's last temporary directory is this link's
    // input of the same stable name.
    let current: rustc_hash::FxHashMap<String, &str> = request
        .common
        .inputs
        .iter()
        .filter_map(|input| input.kind.file_path())
        .map(|path| (bald_input_name::stable_input_name(path).into_owned(), path))
        .collect();
    let mut changed = BTreeMap::new();
    let mut repairs = Vec::new();
    let mut budget = 0u64;
    let first = selected.is_none();
    let mut carried = take_carry().filter(|carry| !first && carry.revision == revision);
    let carried_chunks = carried.as_mut().and_then(|carry| carry.chunks.take());
    // Whether every carried input this attempt meets is reused as it was.
    let mut reused = carried.is_some();
    let mut facts = BTreeMap::new();
    let mut extra_inputs = Vec::new();
    let mut removed = Vec::new();
    let mut recorded = Vec::with_capacity(notes.counts.notes);
    for _ in 0..notes.counts.notes {
        recorded.push(notes.cursor.next_note().ok_or(CACHE)?);
    }
    // Direct provenance distinguishes compiler units from thin-library
    // dependencies whose filenames also end in .rcgu.o. Index only the direct
    // manifest.
    for _ in 0..notes.counts.misses {
        let path = notes.cursor.next_path().ok_or(CACHE)?.path;
        // A library may now shadow the one whose code the image holds.
        if unswept && bald_fast_relink_cache::miss_appeared(context.cache_read().chroot(), path) {
            return Err("a file the last link looked for and did not find now exists".into());
        }
    }
    let old_order = (0..notes.counts.direct_inputs)
        .map(|_| notes.cursor.next_path().map(|p| p.path).ok_or(CACHE))
        .collect::<Result<Vec<_>, _>>()?;
    // A command line may name one input more than once (CMake repeats
    // system libraries); only one name standing for two paths is ambiguous.
    let mut old_direct = rustc_hash::FxHashMap::default();
    for &path in &old_order {
        if *old_direct.entry(bald_input_name::stable_input_name(path)).or_insert(path) != path {
            return Err(bald_relink_reason::Decline::because(
                bald_relink_reason::Cause::InputManifest,
                "ambiguous prior direct input manifest",
            )
            .into());
        }
    }
    let was: Vec<_> = old_order
        .iter()
        .map(|p| bald_input_name::stable_input_name(p))
        .filter(|p| current.contains_key(p.as_ref()))
        .collect();
    let now: Vec<_> = request
        .common
        .inputs
        .iter()
        .filter_map(|input| match &input.kind {
            bald_args_common::InputKind::File(p) => Some(bald_input_name::stable_input_name(p)),
            bald_args_common::InputKind::ScriptFile(f) => f.path.to_str().map(bald_input_name::stable_input_name),
            bald_args_common::InputKind::NativeFile(_)
            | bald_args_common::InputKind::Lib(_)
            | bald_args_common::InputKind::Framework(_) => None,
        })
        .filter(|p| old_direct.contains_key(p.as_ref()))
        .collect();
    if was != now {
        return Err("retained direct inputs changed order".into());
    }
    if !notes.cursor.is_finished() {
        return Err(CACHE.into());
    }
    // Each input's current path and stat, in parallel: a big link has tens
    // of thousands, and Windows opens each one to stat it. A codegen unit
    // rustc no longer makes has neither.
    let checks: Vec<_> = {
        use rayon::prelude::*;
        par.iter(&recorded)
            .map(|note| {
                let stable = bald_input_name::stable_input_name(note.path);
                let direct = old_direct.get(stable.as_ref()).is_some_and(|path| *path == note.path);
                let name = if direct { stable } else { std::borrow::Cow::Borrowed(note.path) };
                if churn_matches && name.ends_with(".rcgu.o") && direct && !current.contains_key(name.as_ref()) {
                    return (name, None);
                }
                let path = current.get(name.as_ref()).copied().unwrap_or(note.path);
                // Keep the command's spelling for the manifest. Check and
                // read the same file the full link finds under --chroot.
                let disk = context.resolve(Path::new(path));
                let unchanged = bald_input_generation_note::path_note_time(&disk).is_some_and(|(size, time)| {
                    size == note.size && time.mtime_ns == note.mtime_ns && time.stamp == note.stamp
                });
                let stat = (!unchanged).then(|| {
                    let (metadata, id) = stat_path(&disk)?;
                    let time = bald_input_generation_note::path_note(&disk, &metadata);
                    Some((disk, time, id))
                });
                (name, Some((path, stat)))
            })
            .collect()
    };
    // Rebuilt Debug static libraries run to hundreds of MiB each.
    const BUDGET: u64 = 4 << 30;
    // Refuse a rebuild of most inputs (a version bump) from their sizes,
    // before reading gigabytes of them only to link in full.
    let changed_bytes = recorded
        .iter()
        .zip(&checks)
        .filter_map(|(note, (_, checked))| {
            let (_, stat) = checked.as_ref()?;
            let (_, time, id) = stat.as_ref()?.as_ref()?;
            (id.size != note.size || time.mtime_ns != note.mtime_ns || time.stamp != note.stamp).then_some(id.size)
        })
        .fold(0u64, u64::saturating_add);
    if changed_bytes > BUDGET {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::Performance,
            "more than 4 GiB of inputs changed",
        )
        .into());
    }
    // Which inputs changed by their stat, in order; then their bytes, read
    // and hashed in parallel (a commit that touched a common header changes
    // dozens of objects, which read one at a time took 0.3 s on Godot).
    let mut candidates = Vec::new();
    for (note, (name, checked)) in recorded.iter().zip(checks) {
        let Some((path, stat)) = checked else {
            removed.push(name.into_owned());
            continue;
        };
        renamed |= path != note.path;
        let Some(stat) = stat else {
            continue;
        };
        let (disk, stat_time, id) = stat.ok_or_else(|| format!("{path} is gone"))?;
        if id.size == note.size && stat_time.mtime_ns == note.mtime_ns && stat_time.stamp == note.stamp {
            continue;
        }
        budget = budget.saturating_add(id.size);
        if budget > BUDGET {
            return Err(bald_relink_reason::Decline::new(
                bald_relink_reason::Kind::Performance,
                "more than 4 GiB of inputs changed",
            )
            .into());
        }
        let entry = carried.as_mut().and_then(|carry| carry.inputs.remove(name.as_ref()));
        reused &= entry.as_ref().is_none_or(|entry| entry.0 == id);
        let entry = entry.filter(|entry| entry.0 == id).map(|(_, data, time, digest)| (data, time, digest));
        candidates.push((note, name, path, disk, id, entry));
    }
    let candidates: Vec<_> = {
        use bald_par::ParIteratorExt;
        use rayon::prelude::*;
        par.into_iter(candidates)
            .map_par(|par, (note, name, path, disk, id, entry)| {
                let read = entry.map_or_else(
                    || {
                        let file = disk.to_str().ok_or_else(|| format!("cannot name the file for {path}"))?;
                        bald_pe_relink_input::read(par, file, id, BUDGET)
                    },
                    Ok,
                );
                (note, name, path, id, read)
            })
            .collect()
    };
    for (note, name, path, id, read) in candidates {
        let (data, time, digest) = read?;
        let size = data.as_ref().len() as u64;
        repairs.push((note.size_field_offset, size.to_le_bytes().to_vec()));
        repairs.push((note.mtime_field_offset, time.mtime_ns.to_le_bytes().to_vec()));
        repairs.push((note_stamp_field_offset(note.mtime_field_offset), time.stamp.to_le_bytes().to_vec()));
        repairs.push((note.content_hash_field_offset, digest.to_le_bytes().to_vec()));
        // An unknown hash (an unhashed large input) proves nothing.
        if digest == bald_input_fingerprint::UNKNOWN_CONTENT_HASH
            || digest != note.content_hash
                && !bald_pe_relink_input::only_names_its_directory(
                    data.as_ref(),
                    (note.path, path),
                    (note.size, note.content_hash),
                )
        {
            facts.insert(name.to_string(), (id, time, digest));
            changed.insert(name.into_owned(), data);
        }
    }
    timer.phase("pe-relink-read");
    // Proofs point into the carried bytes: only while all of them are kept.
    let carried = carried.filter(|carry| reused && carry.inputs.is_empty());
    if request.common.stats && carried.is_some() {
        let _ =
            writeln!(std::io::stderr(), "bald: pe-relink-carried: {} changed inputs and their proofs", changed.len());
    }
    let proved = carried.map(|carry| carry.proved).unwrap_or_default();
    // Codegen-unit objects the cache has no record of: whole, as objects
    // the patch adds (or added before, and proves by their bytes).
    let mut added = false;
    for (name, path) in &current {
        if churn_matches && name.ends_with(".rcgu.o") && !old_direct.contains_key(name.as_str()) {
            added = true;
            let mut source = context
                .resolve(Path::new(path))
                .to_str()
                .and_then(bald_input_cache_manifest::read)
                .ok_or_else(|| format!("{path} changed while it was read"))?;
            source.note.path = (*path).to_owned();
            extra_inputs.push(source.note.clone());
            changed.insert(name.clone(), InputBytes::Source(source));
        }
    }
    // A successful membership change will publish a complete current manifest.
    let removed_paths: Vec<_> =
        removed.iter().filter_map(|name| old_direct.get(name.as_str()).map(|path| (*path).to_owned())).collect();
    let churned = added || !removed.is_empty();
    renamed |= churned;
    if changed.is_empty() && removed.is_empty() {
        return Err("no input's contents changed".into());
    }
    bald_pe_relink_input::rebuild_resources(
        par,
        &mut changed,
        &|path| std::fs::read(context.resolve(path)),
        context.cache_read(),
        context.cache_recorder(),
        request.options,
    )?;
    #[cfg(target_os = "linux")]
    if runs(request.output()) {
        return Err(bald_relink_reason::Decline::proof("another process has the output mapped").into());
    }
    // A patch of many changed inputs (a commit that changed a common
    // header) can take longer than the full link it stands in for: decline
    // it before reading the patch state. Not where links are compared
    // (`BALD_INTERNAL_REPLACE_SPACING=0`): what a link does must not follow
    // from how long another took.
    if bald_env::replace_spacing() != bald_env::ReplaceSpacing::Off
        && bald_pe_incr_files::Costs::read(context.cache_read()).stops_patch(changed.len())
    {
        bald_pe_incr_files::note_stopped(context.cache_read());
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::Performance,
            format!("a full link is predicted faster than a patch of {} changed inputs", changed.len()),
        )
        .into());
    }
    // The link warns of an `/aligncomm` name that no object has.
    if request.options.directives.iter().any(|directive| directive.starts_with("/aligncomm:")) {
        return Err(bald_relink_reason::Decline::proof("/aligncomm names a symbol an edit may add or remove").into());
    }
    // The full link's warnings that still hold, by each input's path.
    let path_of = |name: &str| current.get(name).copied().unwrap_or(name).to_owned();
    let weak_warnings = std::cell::OnceCell::new();
    let warnings = bald_pe_relink_warnings::replay_with_weak(
        warned,
        changed.iter().map(|(n, d)| (path_of(n), d.as_ref())),
        removed.iter().map(|n| path_of(n)),
        |_, _| {
            if !request.options.lld_link
                || request.options.allow_duplicate_weak.unwrap_or(request.options.lld_mingw)
                || !request.options.force_multiple
                || churned
                || renamed
                || selected.is_some()
            {
                return false;
            }
            *weak_warnings.get_or_init(|| {
                let prove = || {
                    let bytes = bald_pe_incr_files::read_state(par, context.cache_read())?;
                    let state = bald_pe_incr_state::state::State::decode(&bytes)?;
                    bald_pe_incr_weak_state::warnings::unchanged(
                        par,
                        context.cache_read(),
                        &state,
                        changed.iter().map(|(name, data)| (name.as_str(), data.as_ref())),
                        warned.iter().filter_map(|warning| bald_pe_relink_warnings::duplicate_weak_warning(warning)),
                    )
                };
                prove().is_some()
            })
        },
    )?;
    let snapshot_path = patch_path(context.cache_read()).ok_or(CACHE)?;
    let (encoded, recorded) = bald_pe_incr_files::load(par, context.cache_read());
    timer.phase("pe-relink-load");
    if encoded.is_none() && recorded.is_none() {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::State,
            "no readable patch state is available from the previous PE link",
        )
        .into());
    }
    if revision == PeRevision::default()
        || !(recorded.as_deref().and_then(bald_pe_incr_state::state::State::recorded_revision) == Some(revision)
            || encoded.as_deref().and_then(incremental::recorded_revision) == Some(revision))
    {
        return Err(bald_relink_reason::Decline::new(
            bald_relink_reason::Kind::State,
            "the patch proofs belong to another cache generation or committed PE update",
        )
        .into());
    }
    let unreadable = "the output is missing, larger than 4 GiB or changing";
    let (_, identity) = stat_path(request.output()).ok_or(unreadable)?;
    let chunks: Chunks = carried_chunks.filter(|(id, _)| *id == identity).map(|(_, chunks)| chunks).unwrap_or_default();
    // Re-placing first: it covers nearly every edit the in-place patch
    // does, and more. The in-place patch, with its own snapshot, is the
    // fallback; whichever commits retires the other's state.
    let pseudo = recorded.as_deref().is_some_and(|state| bald_pe_incr_container::recorded_pseudo(state) == Some(true));
    let replacing = if preserve_geometry {
        Err("the map or base file requires fixed contribution geometry".into())
    } else {
        replace(
            par,
            Commit {
                absolute: None,
                extra_inputs: extra_inputs.clone(),
                removed_inputs: removed.clone(),
                removed_paths: removed_paths.clone(),
                context,
                cache,
                request,
                identity,
                pdb: None,
                writes: Vec::new(),
                revision,
                len: None,
                saves: Vec::new(),
                side_writes: Vec::new(),
                tails: Vec::new(),
                removes: vec![snapshot_path.clone()],
                repairs: repairs.clone(),
                renamed,
                args,
                warnings_changed: warnings != warned,
                warnings: warnings.clone(),
            },
            &changed,
            &removed,
            encoded.as_deref(),
            recorded,
            timer,
            (selected, &proved, &chunks),
        )
    };
    let replace_miss = match replacing {
        Ok(result) => return Ok(result),
        Err(miss) => miss,
    };
    // A patch predicted slower than a full link is no faster in place.
    if churned
        || replace_miss.kind == bald_relink_reason::Kind::Performance
        // It does not prove that the edit reaches the same sections.
        || request.gc_sections
        || request.options.eager_auto_import()
        || pseudo
        || matches!(
            replace_miss.cause,
            bald_relink_reason::Cause::InputManifest | bald_relink_reason::Cause::ArchiveSelectionChanged
        )
    {
        // The retry with the archives' selection reads the same inputs.
        if first
            && replace_miss.cause == bald_relink_reason::Cause::ArchiveSelectionChanged
            && facts.len() == changed.len()
        {
            let inputs = (changed.into_iter())
                .filter_map(|(name, data)| {
                    facts.remove(&name).map(|(id, time, digest)| (name, (id, data, time, digest)))
                })
                .collect();
            let chunks = Some((identity, chunks));
            let carry = Carry { revision, inputs, proved, chunks };
            CARRY.with(|carried| *carried = Some(carry));
        }
        return Err(replace_miss);
    }
    let PatchPermission::InPlaceAllowed(permit) = permission else { return Err(replace_miss) };
    if request.common.stats {
        let _ = writeln!(std::io::stderr(), "bald: incremental patch tries in place: {}", replace_miss.reason);
    }
    let both = |miss: incremental::Miss| {
        let mut changed = miss.changed;
        changed.extend(replace_miss.changed.iter().cloned());
        incremental::Miss {
            kind: replace_miss.kind,
            cause: miss.cause,
            replace_cause: replace_miss.cause.clone(),
            reason: format!("{}; in place: {}", replace_miss.reason, miss.reason),
            changed,
        }
    };
    let Some(encoded) = &encoded else {
        return Err(both("the patch snapshot is missing or larger than 128 MiB".into()));
    };
    if generation == Generation::default() || incremental::recorded_revision(encoded) != Some(revision) {
        return Err(both(
            bald_relink_reason::Decline::new(
                bald_relink_reason::Kind::State,
                "the patch snapshot belongs to another cache generation",
            )
            .into(),
        ));
    }
    // Prove the plan against a read-only map first: most declines (a symbol
    // count, a moved section) need no private copy of the whole image.
    if let Some(mapped) = std::fs::File::open(request.output())
        .ok()
        .filter(|file| bald_input_cache_io::stat_file(file) == Some(identity))
        // SAFETY: a read-only map of the output whose identity was just
        // checked; the copy below is read and checked again before use.
        .and_then(|file| unsafe { memmap2::Mmap::map(&file) }.ok())
    {
        let proof = prepare_in_place(par, &permit, encoded, &changed, &mapped, preserve_geometry);
        proof.map_err(both)?;
    }
    let (mut image, _) = request
        .output()
        .to_str()
        .and_then(|path| read_stable_patch_candidate(path, identity, 4u64 << 30))
        .ok_or_else(|| both(unreadable.into()))?;
    timer.phase("pe-patch-load");
    let plan = prepare_in_place(par, &permit, encoded, &changed, &image, preserve_geometry).map_err(both)?;
    timer.phase("pe-patch-image");
    let (mut plan, pdb) = if let Some(path) = &request.options.pdb {
        let unreadable = "the PDB is missing, larger than 4 GiB or changing";
        let (_, id) = stat_path(path).ok_or(unreadable)?;
        let (bytes, _) =
            path.to_str().and_then(|path| read_stable_patch_candidate(path, id, 4u64 << 30)).ok_or(unreadable)?;
        timer.phase("pe-patch-pdb-load");
        let (plan, writes) =
            incremental::prepare_pdb(par, plan, &bytes, request.options.pdb_page_size, &mut |name| timer.phase(name))
                .map_err(|why| both(why.into()))?;
        timer.phase("pe-patch-pdb-prepare");
        (plan, Some((path, id, writes)))
    } else {
        (plan.into_image(), None)
    };
    let mut overlay = bald_pe_incr_image::image::Image::new(&image);
    for (at, bytes) in &plan.writes {
        overlay.write(*at, bytes).map_err(|why| both(why.into()))?;
    }
    overlay.discard_unchanged_pages();
    let checksum = overlay.refresh_pe_checksum().map_err(|why| both(why.into()))?;
    drop(overlay);
    if let Some(write) = checksum {
        plan.writes.push(write);
    }
    for (at, bytes) in &plan.writes {
        image
            .get_mut(*at..at.saturating_add(bytes.len()))
            .ok_or("a patch write is outside the output")?
            .copy_from_slice(bytes);
    }
    let revision = PeRevision(bald_cache_generation::fresh());
    let mut snapshot = plan.snapshot;
    incremental::bind_revision(&mut snapshot, revision).ok_or("cannot commit the patch snapshot revision")?;
    let snapshot = incremental::finish_snapshot(par, snapshot, &image);
    commit(
        par,
        &Commit {
            absolute: None,
            extra_inputs,
            removed_inputs: removed.clone(),
            removed_paths,
            context,
            cache,
            request,
            identity,
            pdb,
            writes: plan.writes,
            revision,
            len: None,
            saves: vec![(snapshot_path, snapshot)],
            side_writes: Vec::new(),
            tails: Vec::new(),
            removes: (state_path(context.cache_read()).into_iter())
                .chain(uses_paths(context.cache_read()).into_iter().flatten())
                .collect(),
            repairs,
            renamed,
            args,
            warnings_changed: warnings != warned,
            warnings: warnings.clone(),
        },
        timer,
    )
}

/// Whether another process has the output mapped. Wine maps the sections of a
/// program it runs that are page-aligned in the file, and always its header:
/// patched in place, they would change under it. A full link makes a new file.
///
/// A lease, one system call, tells the usual case, that nobody has the output
/// open. Many who do are harmless (a Wine server that has yet to close an ended
/// program, an indexer, an editor), so look then for a mapping, and give one
/// that is about to go a moment.
#[cfg(target_os = "linux")]
fn runs(output: &Path) -> bool {
    use bald_output_lease::{check_exclusive, mapped_elsewhere};
    let Ok(file) = std::fs::OpenOptions::new().read(true).write(true).open(output) else { return false };
    // Not where leases do not work, or for another user's file.
    let refused = || check_exclusive(&file).is_err_and(|error| error.kind() == std::io::ErrorKind::WouldBlock);
    let mapped = || refused() && mapped_elsewhere(&file);
    mapped()
        && (0..2).all(|_| {
            std::thread::sleep(std::time::Duration::from_millis(5));
            mapped()
        })
}

fn prepare_in_place(
    par: &bald_par::Par,
    _: &InPlacePermit,
    encoded: &[u8],
    changed: &std::collections::BTreeMap<String, InputBytes>,
    image: &[u8],
    fixed: bool,
) -> Result<incremental::Plan, incremental::Miss> {
    if fixed {
        incremental::prepare_fixed_geometry(par, encoded, changed, image)
    } else {
        incremental::prepare(par, encoded, changed, image)
    }
}

/// Let the recorded proof name `sides` as they are now: copies of the recorded
/// outputs, which the caller found intact, put back where those were deleted.
/// Unless their sizes and modification times are the recorded ones and every
/// other output is unchanged, the proof stays, and the next read declines.
fn adopt_copies(cache: CacheRead<'_>, request: &LinkRequest<'_, '_>, sides: &[(PathBuf, &str)]) {
    let restored: Vec<&Path> = sides.iter().map(|(path, _)| path.as_path()).collect();
    let adopt = || {
        let at = bald_pe_relink_artifact::proof_path(cache)?;
        let old = read_bounded::<{ 1 << 20 }>(&at)?;
        let sides = SideOutputs::read(&request.cache_side_outputs())?;
        sides.copied(&old, &restored).then(|| save_bytes(&at, &sides.proof()))?
    };
    let _ = adopt();
}
