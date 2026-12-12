use bald_fast_relink_commit::patched_identity;
use bald_fast_relink_commit::transaction::Transaction;
use bald_input_cache_state::CacheCommit;
use bald_input_load::InputContext;
use bald_output_side::save_bytes;
use bald_pe_driver_types::LinkRequest;
use bald_pe_relink_artifact::{Proof, Update};
use std::path::{Path, PathBuf};
pub const PDB_KEPT: &str = ".pdb-output";
/// Keep the image and PDB beside the cache, so a relink can patch them after
/// rustc deletes them. Run once the outputs are in place. Only Windows keeps
/// the image: the side-output proof needs its file identity, which only a
/// hard link preserves, so a restored copy would still link in full.
pub fn retain_outputs(par: &bald_par::Par, output: &Path, pdb: Option<&Path>, cache: &Path) {
    if cfg!(windows) {
        bald_output_retain::retain(par, output, cache);
    }
    if let Some(pdb) = pdb {
        bald_output_retain::retain_side(par, pdb, cache, PDB_KEPT);
    }
}

/// Everything a patch writes, prepared before any of it is.
pub struct Commit<'r, 'c, 'k, 'v, 'a> {
    pub extra_inputs: Vec<bald_input_cache_manifest::Note>,
    pub removed_inputs: Vec<String>,
    pub removed_paths: Vec<String>,
    pub absolute: Option<bald_pe_incr_source_state::Pending>,
    pub context: &'r InputContext<'c>,
    pub cache: CacheCommit<'k>,
    pub request: &'r LinkRequest<'v, 'a>,
    pub identity: bald_input_name::MetadataIdentity,
    pub pdb: Option<(&'r PathBuf, bald_input_name::MetadataIdentity, bald_pe_incremental::incremental::PdbPlan)>,
    pub writes: Vec<(usize, Vec<u8>)>,
    pub revision: [u8; 16],
    /// The image's new length, if it changes.
    pub len: Option<u64>,
    /// Patch state files to write, and to remove, once the image is written.
    pub saves: Vec<(PathBuf, Vec<u8>)>,
    /// State files to rewrite in place: writes at offsets, and new lengths.
    pub tails: Vec<(PathBuf, bald_pdb_uses::uses::FileWrites)>,
    pub removes: Vec<PathBuf>,
    /// Cache note fields to rewrite: an offset and its little-endian bytes.
    pub repairs: Vec<(usize, Vec<u8>)>,
    pub renamed: bool,
    pub old_args_hash: u64,
    pub args: bald_cache_metadata_types::ArgumentIdentity,
    pub warnings: Vec<bald_pe_warning::Warning>, // The full link's warnings that still hold.
    pub warnings_changed: bool,
}

/// A cache field write that must land for the patch to commit.
fn written(ok: bool) -> anyhow::Result<()> {
    anyhow::ensure!(ok, "the relink cache cannot be updated");
    Ok(())
}

/// Where cargo uplifts an output rustc links into its `deps` directory: the
/// same name one directory up (`target/debug/deps/app.exe` to
/// `target/debug/app.exe`, and its PDB alike), which cargo hard-links to the
/// output after each build. A patch may write through that name: cargo would
/// link it to the patched output anyway. `None` outside a `deps` directory.
fn cargo_uplift(output: &Path) -> Option<PathBuf> {
    let deps = output.parent()?;
    if deps.file_name()? != "deps" {
        return None;
    }
    Some(deps.parent()?.join(output.file_name()?))
}

/// Write a prepared patch: the cache's output identity is disowned first
/// and written last, so a crash leaves no reusable proof for a partly
/// written image.
pub fn commit(
    par: &bald_par::Par,
    c: &Commit<'_, '_, '_, '_, '_>,
    timer: &mut bald_timing::Timer,
) -> Result<bald_error_core::Result<()>, bald_pe_incremental::incremental::Miss> {
    use bald_input_cache_io::{stat_file, write_all_at};
    const CACHE: &str = "the relink cache is unreadable";
    let request = c.request;
    let manifest = if c.renamed || !c.extra_inputs.is_empty() {
        let direct: Vec<_> = request.inputs.iter().filter_map(|input| input.kind.file_path()).collect();
        Some(
            bald_input_cache_manifest::prepare(c.cache.read(), &c.repairs, &direct, &c.removed_inputs, &c.extra_inputs)
                .ok_or(bald_relink_reason::Decline::because(
                    bald_relink_reason::Cause::InputManifest,
                    "current input manifest cannot be proved",
                ))?,
        )
    } else {
        None
    };
    let side_outputs =
        Proof::read(par, c.cache.read(), request).ok_or("the side outputs changed during patch preparation")?;
    // Open all destinations and recheck identities before modifying anything.
    let raced = "the output or PDB changed during the patch";
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(request.output)
        .map_err(|e| format!("cannot open the output: {e}"))?;
    if stat_file(&file) != Some(c.identity) {
        return Err(raced.into());
    }
    let pdb_file = if let Some((path, id, writes)) = &c.pdb {
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("cannot open the PDB: {e}"))?;
        if stat_file(&file) != Some(*id) {
            return Err(raced.into());
        }
        Some((*path, file, writes))
    } else {
        None
    };
    // An output a patch would refuse to stage (another hard link to it
    // beside bald's own and, for rustc's links, cargo's uplift) links in
    // full, before anything is disowned or written. Refusing the uplift as
    // well fully relinked every edit of a cargo build on Windows: 6.5-8 s
    // against 0.9-2.1 s patched for ruff's dev build.
    let cache_path = c.cache.cache_path();
    let rustc = bald_output_retain::driven_by_rustc(request.inputs.iter().filter_map(|input| input.kind.file_path()));
    let peers = |path: &Path, kept: Option<PathBuf>| -> Vec<PathBuf> {
        kept.into_iter().chain(rustc.then(|| cargo_uplift(path)).flatten()).collect()
    };
    let output_peers = peers(request.output, cache_path.map(bald_output_retain::path_beside));
    let pdb_peers = pdb_file
        .as_ref()
        .map(|(path, _, _)| peers(path, cache_path.map(|cache| bald_input_cache_io::side_file(cache, PDB_KEPT))));
    let reusable = |path: &Path, file: &std::fs::File, mode, peers: &[PathBuf]| {
        bald_output_io::reusable_in_place_among(path, file, mode, &peers.iter().map(PathBuf::as_path).collect::<Vec<_>>())
    };
    if !reusable(request.output, &file, bald_output_io::OutputMode::Executable, &output_peers)
        || pdb_file
            .as_ref()
            .zip(pdb_peers.as_ref())
            .is_some_and(|((path, pdb, _), peers)| !reusable(path, pdb, bald_output_io::OutputMode::Regular, peers))
    {
        return Err(bald_relink_reason::Decline::proof("the output or PDB has other hard links").into());
    }
    let tx = Transaction::open(c.cache).ok_or(CACHE)?;
    let result = (|| -> anyhow::Result<()> {
        let staged = side_outputs.stage(par, request)?;
        // Disown the output before mutation, as every format's commit does:
        // until the final identity below, no proof can reuse this cache for
        // a partly written image, PDB or patch state.
        let tx = tx.disown().ok_or_else(|| anyhow::anyhow!("the relink cache cannot be updated"))?;
        // Staged, so a patch interrupted outright leaves neither torn. The
        // copies `retain_outputs` kept are hard links of these on Windows.
        let stage = |path: &Path, file: &std::fs::File, mode, peers: &[PathBuf]| {
            let peers: Vec<_> = peers.iter().map(PathBuf::as_path).collect();
            bald_output_io::stage_for_patch_among(path, file, request.output_transaction, mode, &peers)
        };
        stage(request.output, &file, bald_output_io::OutputMode::Executable, &output_peers)?;
        if let Some(((path, pdb, _), peers)) = pdb_file.as_ref().zip(pdb_peers.as_ref()) {
            stage(path, pdb, bald_output_io::OutputMode::Regular, peers)?;
        }
        bald_output_patch_write::write_mapped(par, &file, &c.writes, c.len)?;
        if let Some((_, pdb, writes)) = &pdb_file {
            bald_output_patch_write::write_mapped(par, pdb, &writes.writes, Some(writes.len as u64))?;
        }
        let published = staged.publish(par)?;
        if let Some(digests) = bald_input_cache_state::output_digests(c.cache.read()) {
            let dirty: Vec<_> = (c.writes.iter()).map(|(at, b)| *at..at + b.len()).collect();
            digests.note_patched(par, request.output, &dirty);
        }
        // No fsync, as full links write without one: the next link proves the
        // outputs by identity and hash. Syncing flushed every page a recent
        // full link left dirty, over a second for a 1 GiB PDB.
        bald_input_cache_io::touch_modified(request.output)?;
        timer.phase("pe-patch-write");
        // Commit the new patch state before restoring the reusable cache header.
        let mut valid = c.saves.iter().all(|(path, bytes)| save_bytes(path, bytes).is_some());
        for (path, (writes, len)) in &c.tails {
            let rewritten = std::fs::OpenOptions::new().write(true).open(path).and_then(|file| {
                for (at, bytes) in writes {
                    write_all_at(&file, bytes, *at)?;
                }
                file.set_len(*len)
            });
            if rewritten.is_err() {
                let _ = std::fs::remove_file(path);
                valid = false;
            }
        }
        for path in &c.removes {
            let _ = std::fs::remove_file(path);
        }
        timer.phase("pe-patch-state");
        let repaired = tx.repair_notes(&c.repairs);
        let (finished, payload) =
            published.finish(c.cache.read(), if c.pdb.is_some() { Update::Pdb } else { Update::Image });
        valid &= finished;
        if let Some(payload) = payload {
            c.context.defer_before_cache(move |par, context| payload.save(par, context.cache_read()));
        }
        timer.phase("pe-patch-proof");
        // The old mapping may be overwritten by the bounded manifest rewrite.
        if let Some(plan) = &manifest {
            let (notes, at) = plan.notes();
            c.context.record_dependency_notes(notes, at);
        } else {
            c.context.record_cached_dependencies();
        }
        if valid
            && let Some(repaired) = repaired
            && let Some(identity) = patched_identity(par, c.cache, request.output, None)
        {
            let tx = repaired.prepare_pe(
                manifest.as_ref(),
                c.revision,
                c.args.rename_args_hash(),
                if c.renamed && manifest.is_none() { c.old_args_hash } else { c.args.args_hash() },
            )?;
            // The commit marker.
            written(tx.seal_identity(identity))?;
            if let Some(pending) = &c.absolute {
                pending.record();
            }
        }
        // The image is published either way, so this link is done. An
        // invalid patch state leaves the cache disowned, a safe miss for the
        // next link, as `bald_fast_relink_commit::commit_patch` does. Marking
        // the commit also keeps teardown from re-owning that cache.
        bald_input_cache_state::mark_fast_relink_committed(c.cache);
        timer.phase("pe-patch-cache");
        let warnings = bald_pe_relink_warnings::refresh_metadata(
            &c.warnings,
            request.options.dependent_load_flags.is_some(),
            [request.options.guard_cf, request.options.guard_longjmp, request.options.guard_ehcont],
            request.output,
        )?;
        if let Some(cache_path) = c.cache.cache_path() {
            retain_outputs(par, request.output, request.options.pdb.as_deref(), cache_path);
            // Reuse the verified ledger when neither input replay nor metadata
            // changed its contents. A failed previous write leaves an absent
            // ledger, which the next attempt already rejects before patching.
            if c.warnings_changed || warnings.as_ref() != c.warnings {
                bald_pe_relink_warnings::save(cache_path, &warnings);
            }
        }
        timer.phase("patch-link");
        warnings.iter().for_each(|w| request.diagnostics.warn(format_args!("{w}")));
        Ok(())
    })();
    Ok(result.map_err(|e| bald_error::categorize(bald_error_core::ErrorKind::Environment, e)))
}
