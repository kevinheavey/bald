use bald_fast_relink_commit::patched_identity;
use bald_fast_relink_commit::transaction::Transaction;
use bald_input_cache_state::CacheCommit;
use bald_input_load::InputContext;
use bald_output_side::save_bytes;
use bald_pe_driver_types::LinkRequest;
use bald_pe_relink_artifact::{Proof, Update};
use std::path::{Path, PathBuf};
pub const PDB_KEPT: &str = ".pdb-output";
/// The side outputs that Cargo deletes with the image, and what names their copies beside the cache.
pub fn kept_sides(request: &LinkRequest<'_, '_>) -> Vec<(PathBuf, &'static str)> {
    let options = &request.options;
    [(&options.pdb, PDB_KEPT), (&options.out_implib, ".implib-output")]
        .into_iter()
        .filter_map(|(path, suffix)| Some((path.clone()?, suffix)))
        .collect()
}

/// Keep the image and its `sides` beside the cache, so a relink can patch them after
/// Cargo deletes them. Run once the outputs are in place. Windows keeps hard
/// links, for nothing; elsewhere they are copies, so only an output that a
/// link has found deleted gets them (`bald_output_deleted::keeps_copy`).
pub fn retain_outputs(par: &bald_par::Par, output: &Path, sides: &[(PathBuf, &str)], cache: &Path) {
    if !cfg!(windows) && !bald_output_deleted::keeps_copy(cache) {
        return;
    }
    // Cargo hard-links the output as soon as the link is done.
    bald_output_retain::retain_through_links(par, output, cache);
    for (path, suffix) in sides {
        bald_output_retain::retain_side(par, path, cache, suffix);
    }
}

/// [`retain_outputs`] for the outputs of a relink. Off Windows a copy put back
/// for it is no longer beside the cache, so one that changed nothing needs
/// this too. The build need not wait for a copy.
pub fn retain_relinked(par: &bald_par::Par, context: &InputContext<'_>, request: &LinkRequest<'_, '_>, cache: &Path) {
    let sides = kept_sides(request);
    if cfg!(windows) {
        return retain_outputs(par, request.output(), &sides, cache);
    }
    let (output, cache) = (request.output().to_path_buf(), cache.to_path_buf());
    context.defer(move |par, _| retain_outputs(par, &output, &sides, &cache));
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
    pub revision: bald_input_cache_format::PeRevision,
    /// The image's new length, if it changes.
    pub len: Option<u64>,
    /// Patch state files to write, and to remove, once the image is written.
    pub saves: Vec<(PathBuf, Vec<u8>)>,
    /// Side outputs the patch writes itself, such as an import library.
    pub side_writes: Vec<(PathBuf, Vec<u8>)>,
    /// State files to rewrite in place: writes at offsets, and new lengths.
    pub tails: Vec<(PathBuf, bald_pdb_uses::uses::FileWrites)>,
    pub removes: Vec<PathBuf>,
    /// Cache note fields to rewrite: an offset and its little-endian bytes.
    pub repairs: Vec<(usize, Vec<u8>)>,
    pub renamed: bool,
    pub args: bald_cache_metadata_types::ArgumentIdentity,
    pub warnings: Vec<bald_pe_warning::Warning>, // The full link's warnings that still hold.
    pub warnings_changed: bool,
}

/// A cache field write that must land for the patch to commit.
fn written(ok: bool) -> anyhow::Result<()> {
    anyhow::ensure!(ok, "the relink cache cannot be updated");
    Ok(())
}

/// Where cargo uplifts an output rustc links, which cargo hard-links to the
/// output after each build: from its `deps` directory, the same name one
/// directory up (`target/debug/deps/app.exe` to `target/debug/app.exe`);
/// from a newer cargo's build directory, `target/debug/build/<package>/
/// <hash>/out/my_app.exe`, the profile directory under the binary's name,
/// which may have a hyphen where the file has an underscore
/// (`target/debug/my-app.exe`, its PDB `target/debug/my_app.pdb`). A patch
/// may write through those names: cargo would link them to the patched
/// output anyway. Empty for other outputs.
fn cargo_uplift(output: &Path) -> Vec<PathBuf> {
    let (Some(parent), Some(name)) = (output.parent(), output.file_name()) else {
        return Vec::new();
    };
    if parent.file_name().is_some_and(|dir| dir == "deps") {
        return parent.parent().map(|profile| profile.join(name)).into_iter().collect();
    }
    // `out` in `<hash>` in `<package>` in `build` in the profile directory.
    let mut up = parent.ancestors();
    let (Some(out), Some(_hash), Some(_package), Some(build), Some(profile)) =
        (up.next(), up.next(), up.next(), up.next(), up.next())
    else {
        return Vec::new();
    };
    if out.file_name().is_none_or(|dir| dir != "out") || build.file_name().is_none_or(|dir| dir != "build") {
        return Vec::new();
    }
    let mut names = vec![profile.join(name)];
    // Each name once: the hard-link count is checked against the matches.
    if let Some(hyphenated) = name.to_str().map(|name| name.replace('_', "-")).filter(|n| n.as_str() != name) {
        names.push(profile.join(hyphenated));
    }
    names
}

enum Manifest {
    Unchanged,
    Rebuilt(bald_input_cache_manifest::Plan),
}

impl Manifest {
    fn plan(&self) -> Option<&bald_input_cache_manifest::Plan> {
        match self {
            Self::Unchanged => None,
            Self::Rebuilt(plan) => Some(plan),
        }
    }
}

enum Target<'a> {
    Image { path: &'a Path, identity: bald_input_name::MetadataIdentity },
    Pdb { path: &'a Path, identity: bald_input_name::MetadataIdentity },
}

/// A handle stays paired with the same name, permissions and permitted
/// hard links across the preflight and the staging recheck.
struct Destination<'a> {
    path: &'a Path,
    file: std::fs::File,
    mode: bald_output_io::OutputMode,
    peers: Vec<PathBuf>,
}
impl<'a> Destination<'a> {
    fn verify(
        target: Target<'a>,
        cache: Option<&Path>,
        rustc: bool,
    ) -> Result<Self, bald_pe_incremental::incremental::Miss> {
        use bald_output_io::OutputMode;
        let (path, identity, mode, label, kept) = match target {
            Target::Image { path, identity } => {
                (path, identity, OutputMode::Executable, "output", cache.map(bald_output_retain::path_beside))
            }
            Target::Pdb { path, identity } => {
                (path, identity, OutputMode::Regular, "PDB", cache.map(|p| bald_input_cache_io::side_file(p, PDB_KEPT)))
            }
        };
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("cannot open the {label}: {e}"))?;
        if bald_input_cache_io::stat_file(&file) != Some(identity) {
            return Err("the output or PDB changed during the patch".into());
        }
        let mut peers = if rustc { cargo_uplift(path) } else { Vec::new() };
        peers.extend(kept);
        let dest = Self { path, file, mode, peers };
        if !bald_output_io::reusable_in_place_among(path, &dest.file, mode, &dest.peers()) {
            return Err(bald_relink_reason::Decline::proof("the output or PDB has other hard links").into());
        }
        Ok(dest)
    }
    fn peers(&self) -> Vec<&Path> {
        self.peers.iter().map(PathBuf::as_path).collect()
    }
    fn stage(&self, tx: &bald_output_io::OutputTransaction) -> anyhow::Result<()> {
        bald_output_io::stage_for_patch_among(self.path, &self.file, tx, self.mode, &self.peers())
    }
}

/// Write a prepared patch: the cache's output identity is disowned first
/// and written last, so a crash leaves no reusable proof for a partly
/// written image.
pub fn commit(
    par: &bald_par::Par,
    c: &Commit<'_, '_, '_, '_, '_>,
    timer: &mut bald_timing::Timer,
) -> Result<bald_error_core::Result<()>, bald_pe_incremental::incremental::Miss> {
    use bald_input_cache_io::write_all_at;
    const CACHE: &str = "the relink cache is unreadable";
    let request = c.request;
    let direct_inputs = || request.common.inputs.iter().filter_map(|input| input.kind.file_path());
    let manifest = if c.renamed || !c.extra_inputs.is_empty() {
        let direct: Vec<_> = direct_inputs().collect();
        Manifest::Rebuilt(
            bald_input_cache_manifest::prepare(c.cache.read(), &c.repairs, &direct, &c.removed_inputs, &c.extra_inputs)
                .ok_or(bald_relink_reason::Decline::because(
                    bald_relink_reason::Cause::InputManifest,
                    "current input manifest cannot be proved",
                ))?,
        )
    } else {
        Manifest::Unchanged
    };
    let side_outputs =
        Proof::read(par, c.cache.read(), request).ok_or("the side outputs changed during patch preparation")?;
    // Open all destinations and recheck identities before modifying anything.
    let cache_path = c.cache.cache_path();
    let rustc = bald_output_retain::driven_by_rustc(direct_inputs());
    let image = Destination::verify(Target::Image { path: request.output(), identity: c.identity }, cache_path, rustc)?;
    let pdb_file = c
        .pdb
        .as_ref()
        .map(|(path, id, writes)| {
            Destination::verify(Target::Pdb { path, identity: *id }, cache_path, rustc).map(|dest| (dest, writes))
        })
        .transpose()?;
    let tx = Transaction::open(c.cache).ok_or(CACHE)?;
    let result = (|| -> anyhow::Result<()> {
        let staged = side_outputs.stage(par, request)?;
        // Disown the output before mutation, as every format's commit does:
        // until the final identity below, no proof can reuse this cache for
        // a partly written image, PDB or patch state.
        let tx = tx.disown().ok_or_else(|| anyhow::anyhow!("the relink cache cannot be updated"))?;
        // First, so that a failure leaves the image alone, and in the
        // transaction, so that it fails the link: the image's new exports
        // need the import library that lists them.
        for (path, bytes) in &c.side_writes {
            // A missing one was staged above with its old bytes.
            request.output_transaction.discard(path)?;
            bald_output_io::write_artifact(par, path, bytes, request.output_transaction)?;
        }
        // Staged, so a patch interrupted outright leaves neither torn. The
        // copies `retain_outputs` kept are hard links of these on Windows.
        image.stage(request.output_transaction)?;
        if let Some((pdb, _)) = &pdb_file {
            pdb.stage(request.output_transaction)?;
        }
        bald_output_patch_write::write_mapped(par, &image.file, &c.writes, c.len)?;
        let update = if let Some((pdb, writes)) = &pdb_file {
            bald_output_patch_write::write_mapped(par, &pdb.file, &writes.writes, Some(writes.len as u64))?;
            Update::Pdb
        } else {
            Update::Image
        };
        let digests = bald_input_cache_state::output_digests(c.cache.read());
        if let Some(digests) = digests {
            digests.settle_written(request.output_transaction.resolve(request.output()));
        }
        let mut published = staged.publish(par)?;
        let mut valid = true;
        for (path, _) in &c.side_writes {
            valid &= published.rewrote(c.cache.read(), path);
        }
        if let Some(digests) = digests {
            let dirty: Vec<_> = (c.writes.iter()).map(|(at, b)| *at..at + b.len()).collect();
            digests.note_patched(par, request.output(), &dirty);
        }
        // No fsync, as full links write without one: the next link proves the
        // outputs by identity and hash. Syncing flushed every page a recent
        // full link left dirty, over a second for a 1 GiB PDB.
        if !digests.is_some_and(|digests| digests.is_settled()) {
            bald_input_cache_io::touch_modified(request.output())?;
        }
        timer.phase("pe-patch-write");
        // Commit the new patch state before restoring the reusable cache header.
        valid &= c.saves.iter().all(|(path, bytes)| save_bytes(path, bytes).is_some());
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
        valid &= published.finish_deferred(c.context, update);
        timer.phase("pe-patch-proof");
        // The old mapping may be overwritten by the bounded manifest rewrite.
        if let Manifest::Rebuilt(plan) = &manifest {
            let (notes, at) = plan.notes();
            c.context.record_dependency_notes(notes, at);
        } else {
            c.context.record_cached_dependencies();
        }
        if valid
            && let Some(repaired) = repaired
            && let Some(identity) = patched_identity(par, c.cache, request.output(), None)
        {
            let tx = repaired.prepare_pe(manifest.plan(), c.revision, c.args.rename_args_hash(), c.args.args_hash())?;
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
            request.output(),
        )?;
        if let Some(cache_path) = c.cache.cache_path() {
            retain_relinked(par, c.context, request, cache_path);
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
