//! Read-only cache proofs for null and incremental fast relinks.
//!
//! This crate only proves that an existing output can be reused or patched and
//! returns an owned transaction plan. `bald-fast-relink-commit` owns every
//! mutation, while general parse-result caching remains in `bald-input-cache`.

use bald_fast_relink_inspect as inspect;
pub mod retry;
use retry::ReplaceRetry;
pub mod manifest;

use bald_fast_relink_plan::input::{Candidate, CandidateKind, FileCheck, InputManifest};
use bald_fast_relink_plan::{
    CacheUpdatePlan, ChangedInput, FastPatchPlan, FastRelinkMiss, FastVerdict, ForeignChanges, ForeignVerdict,
    NullUpdatePlan,
};
use bald_input_cache_format::Loaded;
use bald_input_cache_io::is_loaded_output;
use bald_input_cache_patch::{BuildIdDescriptor, PatchPlan};
use bald_input_cache_state::{CacheRead, args_identity, output_digests};
use bald_input_patch_bytes::InputBytes;
use bald_performance_policy::fast_relink::PRODUCTION as FAST_RELINK_POLICY;

/// Prove whether the existing output can be reused or incrementally patched.
/// The caller must explicitly commit either successful plan; every doubt
/// returns `Full(reason)` without mutating the cache or output.
pub fn fast_relink<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
) -> FastVerdict {
    fast_relink_with_routes(par, cache, current_direct_inputs, true)
}

/// Decline during inspection when the backend cannot consume deferred routes.
/// A refusal drops every partial plan before any output/cache commit.
pub fn fast_relink_with_routes<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    allow_deferred_routes: bool,
) -> FastVerdict {
    let limit = FAST_RELINK_POLICY.max_rehash_bytes();
    fast_relink_within(par, cache, current_direct_inputs, allow_deferred_routes, limit)
}

/// [`fast_relink_with_routes`] for changed inputs of `limit` bytes at most:
/// more are refused from their sizes, before any is read.
pub fn fast_relink_within<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    allow_deferred_routes: bool,
    limit: u64,
) -> FastVerdict {
    fast_relink_declining(par, cache, current_direct_inputs, (allow_deferred_routes, limit), None, &|_, _| false)
}

/// [`fast_relink_within`] (its `routes` are whether deferred routes are
/// allowed, and the limit), where a changed input that `declined` (given
/// its check and its bytes) is one no patch is built of: its proof fails
/// as a failed patch's does, before its bytes are compared with the image.
/// A caller that would refuse the patch of that input anyway (an object a
/// re-placing patch laid out again) saves building it, and a lone such
/// input leaves `retry` its read for the re-placing patch.
pub fn fast_relink_declining<'arg: 'r, 'link: 'r, 'r>(
    par: &bald_par::Par,
    cache: CacheRead<'link>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    (allow_deferred_routes, limit): (bool, u64),
    retry: Option<&mut Option<ReplaceRetry<'r>>>,
    declined: &(dyn Fn(&FileCheck<'_>, &[u8]) -> bool + Sync),
) -> FastVerdict {
    // Sections placed verbatim are checked against the output itself rather
    // than a stored hash. An unreadable output only makes them all count
    // as changed. The view is only taken once some input changed.
    let output = bald_par::Once::new();
    let map_output = || {
        output.get_or_init(|| {
            let file = cache.output_path().and_then(|path| std::fs::File::open(path).ok());
            // SAFETY: a read-only view of the linker's own output, dropped
            // before any patch is committed to it.
            file.and_then(|file| unsafe { memmap2::Mmap::map(&file) }.ok())
        })
    };
    let reads = inspect::Reads {
        digests: cache.probe_digests(),
        limit,
        map: false,
        map_medium: false,
        requires_patch_entry: true,
        fixed_macho_inputs: None,
        max_files: FAST_RELINK_POLICY.patch_count_limit(),
        rebuilt_limit: None,
        cost: None,
        rebuilt_most: usize::MAX,
        sizes_unchanged: false,
        null_only: false,
    };
    let proved = {
        prove(
            par,
            cache,
            current_direct_inputs,
            reads,
            retry,
            &inspect::Build(&|par, check, data, hash, mtime| {
                if declined(check, &data) {
                    return Err(FastRelinkMiss::PatchProofFailed);
                }
                let loaded = cache.loaded().ok_or(FastRelinkMiss::CacheUnavailable)?;
                let output = map_output().as_deref().unwrap_or_default();
                let file = inspect::build_patch_file(par, loaded, output, check, data, hash, mtime)
                    .ok_or(FastRelinkMiss::PatchProofFailed)?;
                if !allow_deferred_routes && !file.route_changes.is_empty() {
                    // An unhandled numeric route declines the byte patch, not a CET
                    // state proof. Structural re-placement can prove it independently.
                    return Err(FastRelinkMiss::PatchProofFailed);
                }
                Ok(file)
            }),
        )
    };
    let (cache_plan, patch_files) = match proved {
        Ok(proved) => proved,
        Err(miss) => return FastVerdict::Full(miss),
    };
    if patch_files.is_empty() {
        return FastVerdict::Null(cache_plan);
    }
    let Some(loaded) = cache.loaded() else {
        return FastVerdict::Full(FastRelinkMiss::CacheUnavailable);
    };
    // A size relocation in any object may name a resized definition in
    // another. Window restoration cannot update its old applied value.
    if loaded.size_relocations && patch_files.iter().any(|file| file.symbol_sizes_changed) {
        return FastVerdict::Full(FastRelinkMiss::PatchProofFailed);
    }
    FastVerdict::Patch(FastPatchPlan {
        output: PatchPlan {
            lld: false,
            repairs: Vec::new(),

            originals: Vec::new(),
            code_rewrites: Vec::new(),
            metadata: None,
            files: patch_files,
            build_id: (loaded.bid_kind == 1)
                .then_some(BuildIdDescriptor { output_offset: loaded.bid_off, len: loaded.bid_len }),
        },
        cache: cache_plan.into_update(),
    })
}

/// Prove null reuse for a backend that must rebuild after any content drift.
/// Keep the ELF inspection limits and timestamp repairs without building patches.
pub fn null_relink<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    changed: FastRelinkMiss,
) -> Result<NullUpdatePlan, FastRelinkMiss> {
    let reads = inspect::Reads {
        digests: cache.probe_digests(),
        limit: FAST_RELINK_POLICY.max_rehash_bytes(),
        map: false,
        map_medium: false,
        requires_patch_entry: true,
        fixed_macho_inputs: None,
        max_files: FAST_RELINK_POLICY.patch_count_limit(),
        rebuilt_limit: None,
        cost: None,
        rebuilt_most: usize::MAX,
        sizes_unchanged: false,
        null_only: false,
    };
    prove::<std::convert::Infallible>(
        par,
        cache,
        current_direct_inputs,
        reads,
        None,
        &inspect::Build(&|_, _, _, _, _| Err(changed)),
    )
    .map(|(plan, _)| plan)
}

/// [`fast_relink`] for a format that proves and writes its own patches:
/// the same argument, rename, output and input proofs, but each changed
/// input comes back with its new bytes instead of an ELF patch.
pub fn foreign_relink<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    fixed_macho_inputs: Option<&dyn bald_fast_relink_plan::ResizeProof>,
) -> ForeignVerdict {
    foreign_relink_within(
        par,
        cache,
        current_direct_inputs,
        foreign_reads(cache, fixed_macho_inputs.map(bald_fast_relink_plan::Resizes)),
    )
}

/// [`foreign_relink`] for the ELF re-placing patch, which is worth hashing
/// far more changed input for.
pub fn replace_relink<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
) -> ForeignVerdict {
    foreign_relink_within(par, cache, current_direct_inputs, replace_reads(cache))
}

fn replace_reads(cache: CacheRead<'_>) -> inspect::Reads<'_> {
    let limit = FAST_RELINK_POLICY.max_replace_rehash_bytes();
    let (rebuilt_limit, rebuilt_most, rustc) = match rebuilt_limit(cache) {
        Some((bytes, objects, rustc)) => (Some(bytes), objects, rustc),
        None => (None, usize::MAX, false),
    };
    let size = cache.loaded().map_or(0, |loaded| loaded.output().identity().size as usize);
    inspect::Reads {
        limit,
        rebuilt_limit,
        cost: (!rustc).then_some((bald_elf_replace_budget::cost, size)),
        rebuilt_most,
        // A link that looks only for a rebuild that changed nothing.
        sizes_unchanged: bald_elf_replace_spaced::looks_for_unchanged(),
        ..foreign_reads(cache, None)
    }
}

fn foreign_relink_within<'arg>(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    reads: inspect::Reads<'_>,
) -> ForeignVerdict {
    match prove(par, cache, current_direct_inputs, reads, None, &inspect::Build(&foreign_input)) {
        Err(miss) => ForeignVerdict::Full(miss),
        Ok((cache, files)) if files.is_empty() => ForeignVerdict::Null(cache),
        Ok((cache, files)) => ForeignVerdict::Changed(ForeignChanges::new(cache.into_update(), files)),
    }
}

/// [`foreign_relink`] for a link whose arguments the caller proved another
/// way: the cached link's inputs are `manifest`, and only the output and
/// input proofs run.
pub fn foreign_relink_manifest(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    manifest: InputManifest<'_>,
) -> Result<(CacheUpdatePlan, Vec<ChangedInput>), FastRelinkMiss> {
    let loaded = cache.loaded().ok_or(FastRelinkMiss::CacheUnavailable)?;
    // Only the ELF re-placing patch proves a manifest of its own.
    prove_inputs(par, cache, loaded, manifest, replace_reads(cache), false, &inspect::Build(&foreign_input))
        .map(|(plan, files)| (plan.into_update(), files))
        .map_err(|refused| refused.miss)
}

/// The objects a re-placing patch lays out sooner than a full link writes
/// the image. A project whose every edit
/// rebuilds more is told so before a byte of them is read. And whether `rustc` drove it.
fn rebuilt_limit(cache: CacheRead<'_>) -> Option<(u64, usize, bool)> {
    let loaded = cache.loaded()?;
    let direct = loaded.index.keys().filter(|key| !key.contains(&b'(')).filter_map(|key| std::str::from_utf8(key).ok());
    let rustc = bald_output_retain::driven_by_rustc(direct);
    let most = FAST_RELINK_POLICY.replace_sooner_bytes(loaded.output().identity().size, rustc);
    // Or as many as an edit whose patch of this output lost to the link in
    // full, less one: what a patch costs for its size is the project's.
    let learned = bald_elf_replace_spaced::Record::of(cache.cache_path()).learned();
    let objects = FAST_RELINK_POLICY.replace_sooner_objects(loaded.output().identity().size, rustc);
    Some((learned.map_or(most, |lost| most.min(lost.saturating_sub(1))), objects, rustc))
}

/// The patch keeps the changed inputs' bytes for the rest of the process,
/// so they are mapped rather than copied.
fn foreign_reads<'a, 'link: 'a>(
    cache: CacheRead<'link>,
    fixed_macho_inputs: Option<bald_fast_relink_plan::Resizes<'a>>,
) -> inspect::Reads<'a> {
    inspect::Reads {
        digests: cache.probe_digests(),
        limit: FAST_RELINK_POLICY.max_foreign_rehash_bytes(),
        map: true,
        map_medium: false,
        requires_patch_entry: false,
        fixed_macho_inputs,
        max_files: FAST_RELINK_POLICY.max_foreign_patch_files(),
        rebuilt_limit: None,
        cost: None,
        rebuilt_most: usize::MAX,
        sizes_unchanged: false,
        null_only: false,
    }
}

fn foreign_input(
    _: &bald_par::Par,
    check: &FileCheck<'_>,
    data: InputBytes,
    hash: u64,
    mtime: Option<bald_input_name::NoteTime>,
) -> Result<ChangedInput, FastRelinkMiss> {
    Ok(ChangedInput {
        path: check.path.to_owned(),
        cache_path: check.cache_path.to_owned(),
        read_time: data.read_time(),
        data: data.leak(),
        content_hash: hash,
        verified_time: mtime,
        fields: Some(check.fields),
    })
}

/// The proof both verdicts share: the cache bookkeeping, and what `build`
/// made of each changed input.
fn prove<'arg: 'r, 'link: 'r, 'r, P: Send>(
    par: &bald_par::Par,
    cache: CacheRead<'link>,
    current_direct_inputs: &dyn Fn() -> Vec<&'arg str>,
    reads: inspect::Reads,
    retry: Option<&mut Option<ReplaceRetry<'r>>>,
    build: &inspect::Build<'_, P>,
) -> Result<(NullUpdatePlan, Vec<P>), FastRelinkMiss> {
    let Some(loaded) = cache.loaded() else {
        return Err(if cache.is_enabled() { FastRelinkMiss::CacheUnavailable } else { FastRelinkMiss::CacheDisabled });
    };
    let arguments = args_identity(cache).ok_or(FastRelinkMiss::CacheDisabled)?;
    let command =
        manifest::CommandMatch::check(loaded.recorded_command(), arguments.args_hash(), arguments.rename_args_hash())?;
    if loaded.notes.is_empty() {
        return Err(FastRelinkMiss::ManifestMissing);
    }
    let manifest = manifest::decode(loaded, cache.chroot(), command, current_direct_inputs)
        .ok_or(FastRelinkMiss::ManifestRejected)?;
    match prove_inputs(par, cache, loaded, manifest, reads, retry.is_some(), build) {
        Ok(proved) => Ok(proved),
        Err(Refused { miss, read }) => {
            if let (Some(slot), Some(read)) = (retry, read) {
                *slot = Some(read);
            }
            Err(miss)
        }
    }
}

/// The output and input proofs, for the cached link's inputs `manifest`.
fn prove_inputs<'data: 'r, 'link: 'r, 'r, P: Send>(
    par: &bald_par::Par,
    cache: CacheRead<'link>,
    loaded: &'link Loaded<'link>,
    manifest: InputManifest<'data>,
    reads: inspect::Reads,
    retry: bool,
    build: &inspect::Build<'_, P>,
) -> Result<(NullUpdatePlan, Vec<P>), Refused<'r>> {
    let output = cache.output_path().ok_or(FastRelinkMiss::CacheDisabled)?;
    // A changed input of a link that ran LTO is never patched: a native edit
    // can change what the plugin kept, inlined or internalized.
    let reads = inspect::Reads { null_only: manifest.null_only, ..reads };
    if rejects_before_output(reads, loaded, &manifest) {
        return Err(FastRelinkMiss::InputProofFailed.into());
    }
    let output_restored = prove_output(par, cache, loaded, output)?;
    report_output(reads);
    let candidates = bald_fast_relink_sweep::sweep(
        par,
        &manifest,
        reads.fixed_macho_inputs.is_some_and(|p| p.fixed_objects()),
        (reads.requires_patch_entry && !loaded.incremental).then_some(loaded),
    )
    .ok_or(FastRelinkMiss::InputProofFailed)?;
    report_resized(reads, &candidates);
    let file_count = manifest.files.len();
    let inspected = { inspect::inspect(par, loaded, &candidates, file_count, manifest.rename.is_some(), reads, build) };
    let inspection = match inspected {
        Ok(inspection) => inspection,
        Err(miss) => {
            let keep = retry
                && miss == FastRelinkMiss::PatchProofFailed
                && loaded.incremental
                && !manifest.null_only
                && manifest.rename.is_none();
            let read = if keep {
                kept_read(cache, loaded, &candidates, file_count, &manifest.warnings, output_restored)
            } else {
                None
            };
            return Err(Refused { miss, read });
        }
    };
    let plan = NullUpdatePlan::new(
        inspection.repairs,
        manifest.rename,
        output_restored,
        manifest.warnings.iter().map(|&text| text.to_owned()).collect(),
    );
    Ok((plan, inspection.patch_files))
}

/// Why no patch was made, and the one candidate that the re-placing patch may still prove.
struct Refused<'r> {
    miss: FastRelinkMiss,
    read: Option<ReplaceRetry<'r>>,
}

impl From<FastRelinkMiss> for Refused<'_> {
    fn from(miss: FastRelinkMiss) -> Self {
        Self { miss, read: None }
    }
}

fn rejects_before_output(reads: inspect::Reads, loaded: &Loaded<'_>, manifest: &InputManifest<'_>) -> bool {
    reads.requires_patch_entry
        && bald_elf_archive_patch::resize::rejects_before_output(
            loaded,
            manifest.rename.is_some(),
            manifest.files.iter().map(|f| (f.cache_path, f.disk_path.as_ref(), f.size)),
        )
}

fn report_output(reads: inspect::Reads) {
    if let Some(proof) = reads.fixed_macho_inputs {
        proof.output_proven();
    }
}

fn report_resized(reads: inspect::Reads, candidates: &[Candidate<'_, '_>]) {
    if let Some(proof) = reads.fixed_macho_inputs
        && candidates.iter().any(|candidate| candidate.kind == CandidateKind::SizeChanged)
    {
        proof.resized();
    }
}

/// The one candidate whose patch failed. The command, output, missing paths and all other inputs
/// passed this sweep, so the re-placing patch only has to prove that read again.
fn kept_read<'data: 'r, 'link: 'r, 'r>(
    cache: CacheRead<'link>,
    loaded: &'link Loaded<'link>,
    candidates: &[Candidate<'_, 'data>],
    file_count: usize,
    warnings: &[&'data str],
    output_restored: bool,
) -> Option<ReplaceRetry<'r>> {
    let [candidate] = candidates else { return None };
    candidate.observed?;
    Some(ReplaceRetry::new(cache, loaded, candidate, file_count, warnings.to_vec(), output_restored))
}

/// Prove that `output` holds what the cached link left there, and say whether a copy of it was put
/// back.
fn prove_output(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    loaded: &Loaded<'_>,
    output: &std::path::Path,
) -> Result<bool, FastRelinkMiss> {
    // rustc deletes its output before each link: the copy kept beside the
    // cache, if it is the cached output, takes its place.
    let output_restored =
        bald_output_retain::restored(cache, output) || bald_output_retain::restore_in_link(par, cache, output);
    if !output_restored && !output_is_current(loaded, output, cache.cache_path()) {
        return Err(if output_times_moved(loaded, output) {
            FastRelinkMiss::OutputTimesChanged
        } else {
            FastRelinkMiss::OutputChanged
        });
    }
    // Coarse timestamps leave an in-place rewrite within their tick
    // invisible to the identity: there the recorded digest decides.
    let digests = output_digests(cache);
    if !bald_input_cache_io::output_digest::matches_cached(par, loaded, output, digests) {
        return Err(FastRelinkMiss::OutputChanged);
    }
    Ok(output_restored)
}

fn output_is_current(loaded: &Loaded<'_>, output: &std::path::Path, cache: Option<&std::path::Path>) -> bool {
    bald_output_stat::stat_output(output)
        .is_some_and(|stat| stat.metadata.is_file() && is_loaded_output(loaded, &stat, false, cache))
}

/// Whether the output is the recorded file, of the recorded size, with
/// moved times: perhaps a build tool set them (Siso, after a null link, gives
/// the step's outputs one new time). Only an image digest proves its bytes.
fn output_times_moved(loaded: &Loaded<'_>, output: &std::path::Path) -> bool {
    bald_output_stat::stat_output(output).is_some_and(|stat| {
        let id = stat.identity;
        stat.metadata.is_file() && (id.inode, id.device, id.size) == (loaded.out_ino, loaded.out_dev, loaded.out_size)
    })
}

/// Whether `path`, from a cached link's recorded misses, is a file it looked
/// for in vain (not one of the notes kept among them) that now exists.
pub fn miss_appeared(root: Option<&std::path::Path>, path: &str) -> bool {
    !bald_input_cache_notes::environment::is_probe(path)
        && !bald_input_cache_notes::null_only::is_reserved(path)
        && bald_input_cache_notes::diagnostic(path).is_none()
        && !bald_input_file_name::absent(&manifest::disk_path(root, path))
}

/// Whether the previous invocation completed a null or patch relink.
pub fn recent_fast_relink(cache: CacheRead<'_>) -> bool {
    cache.loaded().is_some_and(|loaded| loaded.recent_relink)
}
