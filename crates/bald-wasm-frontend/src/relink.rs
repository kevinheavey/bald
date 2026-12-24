//! The relink cache for WebAssembly links, kept under `--incremental` or a
//! named `BALD_CACHE`: a link records every file it
//! read and every library candidate it missed, and the next link with the
//! same command line proves from those whether the output can stand as it
//! is, or which objects to patch into it (`crates/bald-wasm/README.md`,
//! "Relinks").

use bald_fast_relink_plan::ForeignVerdict;
use bald_input_cache_state::{CacheCommit, CacheSession};
use bald_input_load::InputContext;
use bald_input_name::MetadataIdentity;
use bald_input_storage::LinkStorage;
use bald_wasm_incr_state::stamp::OutputStamp;
use bald_wasm_options::Options;
use std::io::Write as _;

/// Whether this link keeps a relink cache: under `--incremental`, or when
/// `--cache` or `BALD_CACHE` names one. Recording costs a full link several
/// percent and leaves files beside the output, which a one-off link has no
/// use for.
fn caching(opts: &Options) -> Option<bald_env::CacheMode> {
    // WebAssembly links take no `--chroot`. A special output (a FIFO or
    // device) is written through and cannot be reopened to prove or patch.
    let mode = bald_env::cache(opts.cache.as_deref(), bald_special_output::is_special(&opts.module.output));
    let wanted = match mode {
        bald_env::CacheMode::Disabled => false,
        bald_env::CacheMode::Default => opts.incremental,
        bald_env::CacheMode::Path(_) => true,
    };
    (wanted && !opts.lto_adapter.index_only.enabled()).then_some(mode)
}

/// The session that keys this link's cache by its command line and the
/// linker binary, or `None` when caching is off.
pub fn open<'link>(storage: &'link LinkStorage, opts: &Options, argv: &[&str]) -> Option<CacheSession<'link>> {
    let mode = caching(opts)?;
    let argv = opts.relink_args(argv);
    // A reused output keeps the layout of the link that wrote it, and that
    // layout is often decided by no argument (`BALD_INCREMENTAL`, the debug
    // probe), so the keys name it: a link that decides otherwise misses.
    let aux_hash = opts.aux_hash ^ u64::from(opts.incremental);
    let hash = args_hash(&argv, aux_hash);
    // rustc names each codegen unit's object anew on every build. The rename
    // key leaves direct input paths out; the cache still proves the bytes of
    // every renamed file. Reports that name inputs keep the strict key.
    // The churn key leaves rustc's codegen units out, whose set changes as
    // it repartitions a crate: a re-placing patch adds and removes them.
    let (rename, churn) = if opts.map.is_some() || opts.dependency_file.is_some() {
        (hash, 0)
    } else {
        let inputs = direct_inputs(opts, &argv).into_iter();
        let aux = args_hash(&[], aux_hash);
        let hashes = bald_relink_args::argument_hashes(&argv, inputs, std::iter::empty(), None, aux, true);
        (hashes.rename, if opts.incremental { hashes.churn } else { 0 })
    };
    bald_input_cache_state::open_for_output(storage, &mode, &opts.module.output, hash, rename, churn, false)
}

/// rustc deletes its output before every link, so a later relink restores
/// the copy kept beside the cache (`bald_output_retain`); a restore uses it up.
/// cargo hard-links the output as soon as it is released, while the copy runs.
pub fn retain(par: &bald_par::Par, opts: &Options, argv: &[&str], cache: CacheCommit<'_>) {
    if let Some(cache_path) = cache.cache_path()
        && bald_output_retain::driven_by_rustc(direct_inputs(opts, argv).into_iter())
    {
        bald_output_retain::retain_through_links(par, &opts.module.output, cache_path);
    }
}

/// A relink that stood in for a full link is done: release the build, then
/// keep the copy the next relink restores.
pub(crate) fn release_then_retain(
    par: &bald_par::Par,
    opts: &Options,
    argv: &[&str],
    cache: CacheCommit<'_>,
    done: Option<bald_subprocess::Completion>,
) {
    if let Some(completion) = done {
        let _ = bald_subprocess::notify_parent(completion);
    }
    retain(par, opts, argv, cache);
}

fn direct_inputs<'a>(opts: &Options, argv: &[&'a str]) -> Vec<&'a str> {
    opts.direct_input_args(argv)
}

/// FNV-1a over the arguments, the contents of the files they named as the
/// parser read them, and the linker executable's identity, so an upgraded
/// linker never reuses an older one's output.
fn args_hash(argv: &[&str], aux_hash: u64) -> u64 {
    let mut hash = 0xCBF2_9CE4_8422_2325u64;
    let mut mix = |bytes: &[u8]| bald_relink_args::hash_bytes(&mut hash, bytes);
    mix(b"wasm\0");
    #[cfg(unix)]
    mix(&bald_output_stage::umask().to_le_bytes());
    for arg in argv {
        mix(arg.as_bytes());
        mix(&[0]);
    }
    mix(&aux_hash.to_le_bytes());
    if let Some(metadata) = std::env::current_exe().ok().and_then(|exe| std::fs::metadata(exe).ok()) {
        let modified = metadata
            .modified()
            .ok()
            .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |time| time.as_nanos());
        mix(&metadata.len().to_le_bytes());
        mix(&modified.to_le_bytes());
    }
    hash
}

/// Whether this invocation does something besides writing the output — a
/// report, a trace, a side file — that leaving the output alone would not.
pub(crate) fn side_effects(opts: &Options) -> bool {
    opts.print_map
        || opts.why_extract.is_some()
        || opts.module.gc.reports()
        || opts.trace
        || !opts.trace_symbols.is_empty()
        || opts.verbose
        || opts.time_trace.enabled()
        || opts.reproduce.is_some()
        || opts.dependency_file.as_deref().is_some_and(bald_special_output::is_special)
        || opts.lto_object.is_some()
        || opts.lto_adapter.save_temps
        || reports_modules(opts)
        || bald_wasm_options::thin_outputs::requested(&opts.lto_adapter)
        || matches!(opts.build_id, Some(bald_wasm_binary::build_id::BuildId::Uuid))
}

/// Whether LTO reports on each module it compiles, to the terminal or a file.
pub(crate) fn reports_modules(opts: &Options) -> bool {
    opts.lto_adapter.debug_pass_manager || opts.llvm_args.iter().any(|arg| bald_lto_cache_dir::reports_modules(arg))
}

/// Whether a full link records where it put each object's chunks, for a
/// later patch: not when the output depends on more than those bytes.
pub fn records_patches(opts: &Options) -> bool {
    caching(opts).is_some() && !side_effects(opts) && !opts.sections.compressed()
}

/// Try a proven null link or patch before falling back to a full link.
pub fn try_fast(
    par: &bald_par::Par,
    opts: &Options,
    argv: &[&str],
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    timer: &mut bald_timing::Timer,
) -> bool {
    if side_effects(opts) {
        if opts.stats {
            let _ = writeln!(std::io::stderr(), "bald: fast relink declined: the link writes side outputs");
        }
        return false;
    }
    let mut map = opts.map.as_ref().and_then(|map| bald_relink_artifact::map::load(par, cache.read(), map));
    if opts.map.is_some() && map.is_none() {
        if opts.stats {
            let _ =
                writeln!(std::io::stderr(), "bald: fast relink declined: side-output contract: no valid recorded map");
        }
        return false;
    }
    let commit = |transaction: bald_output_io::OutputTransaction| {
        transaction.commit(par).map(bald_wasm_options::remove_superseded).is_ok()
    };
    let current = || direct_inputs(opts, argv);
    let verdict = bald_fast_relink_cache::foreign_relink(par, cache.read(), &current, None);
    if matches!(
        &verdict,
        ForeignVerdict::Full(
            bald_fast_relink_plan::FastRelinkMiss::InspectionBytePolicy { .. }
                | bald_fast_relink_plan::FastRelinkMiss::InspectionFilePolicy { .. }
        )
    ) {
        bald_input_cache_state::veto_replan(cache.read());
    }
    if opts.dependency_file.is_none() && bald_wasm_replace_relink::after_churn(par, cache, opts, &verdict, &current) {
        timer.phase("replace-link");
        return true;
    }
    match verdict {
        ForeignVerdict::Null(plan) => {
            let before = cache.read().loaded().map(|loaded| OutputStamp {
                identity: MetadataIdentity {
                    size: loaded.out_size,
                    mtime_ns: loaded.out_mtime_ns,
                    inode: loaded.out_ino,
                    device: loaded.out_dev,
                },
                ctime_ns: loaded.out_ctime_ns,
            });
            let transaction = bald_output_io::OutputTransaction::default();
            let files = opts.map.as_deref().map(|map| (&*opts.module.output, map));
            let report = files.zip(map.take()).map_or(Ok(()), |(files, retained)| {
                bald_relink_artifact::map::replay(par, context, files, retained, true, &transaction)?;
                transaction.publish(par)
            });
            if report.is_ok() && bald_fast_relink_commit::commit_null(par, cache, &plan).is_ok() {
                if let Some(before) = before {
                    let renamed = plan.rename.as_ref().map_or(&[][..], |rename| &rename.renamed[..]);
                    bald_wasm_incr::follow_null(cache, &opts.module.output, before, renamed);
                }
                if commit(transaction) {
                    timer.phase("null-link");
                    return true;
                }
            }
        }
        ForeignVerdict::Changed(changes) if opts.record_patch => {
            let bytes = opts.map.as_ref().zip(map.take()).and_then(|(path, map)| map.into_bytes(path));
            if opts.map.is_some() && bytes.is_none() {
                return false;
            }
            let bytes = bytes.as_deref();
            // The record describes the output the patch changes.
            bald_relink_artifact::map::before_patch(cache.read());
            let prepare_map = |replacement: Option<&[u8]>| -> Result<_, String> {
                let transaction = bald_output_io::OutputTransaction::default();
                if let Some((path, bytes)) = opts.map.as_ref().zip(replacement.or(bytes)) {
                    bald_output_io::write_artifact(par, path, bytes, &transaction)
                        .and_then(|()| transaction.publish(par))
                        .map_err(|error| format!("{error:#}"))?;
                }
                Ok(transaction)
            };
            match bald_wasm_incr::patch(par, context, cache, opts, &changes, bytes, prepare_map) {
                Ok(transaction) => {
                    if commit(transaction) {
                        if let Some((map, loaded)) = opts.map.as_ref().zip(cache.read().loaded()) {
                            let generation = bald_input_cache_format::Generation(loaded.generation);
                            let output = &opts.module.output;
                            bald_relink_artifact::map::record(par, cache.read(), generation, output, map);
                        }
                        timer.phase("patch-link");
                        return true;
                    }
                }
                Err(reason) => {
                    if opts.stats {
                        let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {reason}");
                    }
                    if bald_wasm_replace_relink::after_decline(par, cache, opts, &changes) {
                        timer.phase("replace-link");
                        return true;
                    }
                }
            }
        }
        ForeignVerdict::Changed(_) if opts.stats => {
            let _ = writeln!(std::io::stderr(), "bald: fast relink declined: changed inputs are not patched");
        }
        ForeignVerdict::Full(miss) if opts.stats => {
            let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {miss}");
        }
        ForeignVerdict::Full(_) | ForeignVerdict::Changed(_) => {}
    }
    false
}

/// Record what the link reads outside its inputs: files named by options,
/// and the library candidates a `-l` search passed over.
pub fn note_side_inputs(par: &bald_par::Par, context: &InputContext<'_>, opts: &Options) -> anyhow::Result<()> {
    if !context.cache_recorder().is_enabled() {
        return Ok(());
    }
    if side_effects(opts) {
        bald_input_cache_state::veto_null(context.cache_recorder());
    }
    for path in &opts.aux_files {
        bald_input_load::mmap_input(par, context, path)?;
    }
    for path in &opts.library_misses {
        bald_input_cache_state::note_miss(context.cache_recorder(), path);
    }
    Ok(())
}

/// What LTO's output depends on beyond the inputs and the command line,
/// so that an unchanged relink may reuse it (never patch it). LLVM options
/// can write files of their own, so a link with any keeps linking in full.
pub fn note_toolchain(context: &InputContext<'_>, opts: &Options, toolchain: &bald_wasm_lto::lto::Toolchain) {
    if !context.cache_recorder().is_enabled() {
        return;
    }
    if !opts.llvm_args.is_empty() {
        bald_input_cache_state::veto_null(context.cache_recorder());
        return;
    }
    // A renamed input is a differently named module to LTO.
    bald_input_cache_state::veto_rename(context.cache_recorder());
    bald_toolchain_proof::environment(context, &[bald_env::Var::Path, bald_env::Var::LtoAdapter]);
    for path in &toolchain.files {
        bald_toolchain_proof::tool(context, path);
    }
    bald_toolchain_proof::null_only(context);
}

/// After the output is published: store what a later null link proves.
/// Best effort, like every cache write.
pub fn finish<'a>(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'a>,
    warned: bool,
    opts: &Options,
    argv: &[&'a str],
    dependencies: Vec<std::path::PathBuf>,
) {
    // A null link would not repeat the warnings.
    if warned {
        bald_input_cache_state::veto_null(context.cache_recorder());
    }
    // The stored notes describe the inputs of the link that wrote them; a
    // full link re-records them all.
    bald_input_cache_state::mark_cache_stale(context.cache_recorder());
    // The direct inputs by position, against which a later link proves renames.
    let direct =
        if bald_input_cache_state::needs_direct_inputs(cache) { direct_inputs(opts, argv) } else { Vec::new() };
    match bald_input_cache_state::finish_recording(cache, direct) {
        Ok(finalized) => {
            bald_input_cache_store::persist_best_effort(par, finalized.with_dependency_order(dependencies), true)
        }
        // No rewrite is stored: the old cache must not take this output.
        Err(_) => bald_input_cache_store::disown_output_best_effort(cache),
    }
}

/// After the cache is stored: the snapshot a later link patches from, or
/// none, since an old one describes another output.
pub fn record(
    opts: &Options,
    cache: CacheCommit<'_>,
    files: &[bald_wasm_incr_snapshot::record::InputFile<'_>],
    placed: Option<bald_wasm_replace_relink::Recorded>,
    mapped: &[(std::path::PathBuf, u64, bald_input_name::NoteTime)],
) {
    if let Some(cache_path) = cache.cache_path() {
        let placed = placed.filter(|_| bald_input_cache_state::null_allowed(cache.read()));
        bald_wasm_replace_relink::record(opts, cache_path, files, placed, mapped);
    }
}
