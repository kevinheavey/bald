use bald_failure::Failure::{self, Malformed};
use bald_file_ranges::{FileRanges, Ranges as _};
use bald_input_cache_io::{settle_staged, stat_path};
use bald_input_cache_state::{CacheCommit, CacheRead};
use bald_input_name::MetadataIdentity;
use bald_output_side::{SideOutputs, output_proof, prove, read_bounded, save_bytes};
use bald_pe_driver_types::LinkRequest;
use std::path::{Path, PathBuf};

/// Where the last link's proof of its side outputs is.
pub fn proof_path(cache: CacheRead<'_>) -> Option<PathBuf> {
    Some(bald_input_cache_io::side_file(cache.cache_path()?, ".pe-outputs"))
}

/// Whether `pdb` is the PDB `image` names: its info stream's age and GUID
/// are the image's CodeView record's. Each link's GUID hashes its inputs,
/// so a PDB whose times a build tool set still names the image it was
/// written with; one from another link does not.
#[doc(hidden)]
pub fn pdb_names_image(image: &Path, pdb: &Path) -> bool {
    let names = || -> Option<bool> {
        let (image, pdb) = (FileRanges::open(image).ok()?, FileRanges::open(pdb).ok()?);
        let headers = bald_pe_incr_tables::headers::Headers::read(&image)?;
        let record = bald_pe_incr_directories::guid::offset_in(&image, &headers)?;
        let guid = bald_pdb_msf::msf::info_guid_offset(&pdb)?;
        // The GUID then the age in the image; the age then the GUID in the PDB.
        let (image_guid, image_age) = (image.array::<16>(record)?, image.array::<4>(record + 16)?);
        let (pdb_guid, pdb_age) = (pdb.array::<16>(guid)?, pdb.array::<4>(guid.checked_sub(4)?)?);
        Some(image_guid == pdb_guid && image_age == pdb_age)
    };
    names() == Some(true)
}

mod payload;
use payload::{Artifact, capture, decode, encode};

#[cfg(test)]
mod tests;

enum SideOutputProof {
    Empty,
    Sealed,
    Captured,
    Reseal,
    Restore(Vec<PathBuf>),
}

/// A verified generation and its optional map replay bytes.
pub struct Proof {
    status: SideOutputProof,
    sides: SideOutputs,
    maps: Vec<(PathBuf, Artifact)>,
    args_hash: u64,
    /// A side output the patch wrote itself (`PublishedArtifacts::rewrote`).
    rewritten: bool,
}
/// Why `Proof::read` declined, as `--stats` reports it.
pub fn declined(cache: CacheRead<'_>, request: &LinkRequest<'_, '_>) -> &'static str {
    #[cfg(not(unix))]
    let _ = request;
    // Creating a Cargo uplift changes the PDB ctime, so the side proof
    // can decline before the destination check sees the extra link.
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let mut paths = std::iter::once(request.output()).chain(request.options.pdb.as_deref());
        if paths.any(|path| path.metadata().is_ok_and(|meta| meta.nlink() > 1)) {
            return "bald: fast relink declined: the output or PDB has other hard links";
        }
    }
    if proof_path(cache).is_none_or(|path| !path.exists()) {
        return "bald: fast relink declined: no link has recorded the PE side outputs, or one is still recording them";
    }
    "bald: fast relink declined: PE side outputs changed since the last link"
}
pub enum Update {
    /// Neither image bytes nor input paths changed.
    Null,
    Image,
    Pdb,
}
impl Proof {
    /// Non-map edits invalidate reuse; missing artifacts and changed maps
    /// require a sealed payload bound to the current image, inputs and paths.
    pub fn read(par: &bald_par::Par, cache: CacheRead<'_>, request: &LinkRequest<'_, '_>) -> Option<Self> {
        let requested = request.cache_side_outputs();
        if requested.is_empty() {
            return Some(Self {
                status: SideOutputProof::Empty,
                sides: SideOutputs::read(&[])?,
                maps: Vec::new(),
                args_hash: 0,
                rewritten: false,
            });
        }
        let sides = SideOutputs::read(&requested)?;
        let old = read_bounded::<{ 1 << 20 }>(&proof_path(cache)?)?;
        // A build tool may set a step's outputs' times (Siso gives every
        // output one new time when one came out unchanged, as a patch leaves
        // an import library and a null link every output). That moves their
        // change times, and after a null link their modification times, the
        // image's included; a PDB dated as the image was is then the same
        // file, its image's digest proven by the re-placing patch an image
        // whose times moved must take. A small artifact the replay payload
        // keeps must still hold its bytes; the PDB, too large to keep, is
        // trusted on its file and size and on naming the image (GUID, age).
        let dated = cache.loaded().and_then(|loaded| {
            let image = bald_output_stat::stat_output(request.output())?.identity;
            ((image.inode, image.device, image.size) == (loaded.out_ino, loaded.out_dev, loaded.out_size)
                && image.mtime_ns != loaded.out_mtime_ns)
                .then_some(image.mtime_ns)
        });
        let current = sides.proof();
        let drifted = (old != current).then(|| sides.time_drift(&old, dated)).flatten();
        let intact = old == current || drifted.is_some();
        if intact && sides.all_missing() {
            return Some(Self {
                status: SideOutputProof::Sealed,
                sides,
                maps: Vec::new(),
                args_hash: 0,
                rewritten: false,
            });
        }
        let args_hash = bald_input_cache_state::args_identity(cache)?.args_hash();
        let paths: Vec<&Path> = requested.iter().map(PathBuf::as_path).collect();
        let mut sealed = false;
        // A retry with the archives' selection relinks inputs of which some
        // changed contents since the link the retained map is bound to, so
        // their manifest cannot match it; hashing the changed inputs to find
        // so (rebuilt Debug libraries run to hundreds of MiB) cost more than
        // the patch's own preparation.
        let retained = (!request.retry_archive_selection).then(|| bald_relink_artifact::load(par, cache)).flatten();
        let map_files: Vec<_> = request.map_files().map(Path::to_path_buf).collect();
        let restorable = |path: &Path| {
            map_files.iter().any(|map| map == path)
                || std::fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
        };
        let maps = if let Some(data) =
            retained.and_then(|bytes| decode(&bytes, &paths, args_hash, cache.cache_path()?, restorable))
        {
            sealed = true;
            data
        } else if intact {
            let optional = request.optional_outputs();
            let captured = capture(&requested, cache.cache_path()?, &map_files, &optional).unwrap_or_default();
            if output_proof(&requested)? != current {
                return None;
            }
            captured
        } else {
            return None;
        };
        // Missing non-map artifacts require retained bytes. Large artifacts
        // omitted by the replay budget retain their ordinary strict proof.
        let allowed: Vec<&Path> = maps.iter().map(|(p, _)| p.as_path()).filter(|path| restorable(path)).collect();
        if !intact && !sides.matches_except(&old, &allowed) {
            return None;
        }
        let drifted = drifted.unwrap_or_default();
        for path in &drifted {
            let kept = (sealed.then(|| maps.iter().find(|(p, _)| p == path))).flatten().and_then(|(_, a)| a.bytes());
            let holds = kept.is_some_and(|kept| std::fs::read(path).is_ok_and(|now| now == kept));
            // GUID and age survive edits elsewhere in the PDB. Only accept
            // this proof when the build tool re-dated both outputs together.
            let redated_pdb = || {
                request.options.pdb.as_ref() == Some(path)
                    && dated.is_some_and(|time| {
                        bald_output_stat::stat_output(path).is_some_and(|stat| stat.identity.mtime_ns == time)
                    })
                    && pdb_names_image(request.output(), path)
            };
            if !holds && !redated_pdb() {
                return None;
            }
        }
        let status = if !intact {
            SideOutputProof::Restore(allowed.into_iter().map(Path::to_path_buf).collect())
        } else if !drifted.is_empty() {
            SideOutputProof::Reseal
        } else if sealed {
            SideOutputProof::Sealed
        } else {
            SideOutputProof::Captured
        };
        Some(Self { status, sides, maps, args_hash, rewritten: false })
    }

    fn save(&self, cache: CacheRead<'_>) -> bool {
        proof_path(cache).is_some_and(|path| save_bytes(&path, &self.sides.proof()).is_ok())
    }

    /// Prove the output at `path`, which the patch wrote: never its old bytes,
    /// nor what another program has since written there, which is asked last.
    fn refresh_rewritten(
        &mut self,
        cache: CacheRead<'_>,
        path: &Path,
        written: &[(PathBuf, MetadataIdentity)],
    ) -> bool {
        let mut valid = self.sides.refresh(path);
        if let Some((_, bytes)) = self.maps.iter_mut().find(|(p, _)| p == path) {
            if let Some(current) = cache.cache_path().and_then(|base| bytes.recapture(path, base)) {
                valid &= current.bytes().is_some_and(|data| self.sides.refresh_bytes(path, data));
                *bytes = current;
            } else {
                valid = false;
            }
        }
        valid && written.iter().all(|(other, ours)| other != path || identity(path) == Some(*ours))
    }

    /// Bring the side outputs up to the image's time, as a full link does:
    /// a build system links for ever if its PDB is older than an input. An
    /// import library keeps its time, for what links against it, while its
    /// contents hold. Whether any changed.
    fn renew(&mut self, request: &LinkRequest<'_, '_>) -> Option<bool> {
        let image = bald_output_stat::stat_output(request.output())?.identity.mtime_ns;
        let implib = request.options.out_implib.clone().or_else(|| request.default_implib());
        let mut outputs = request.cache_side_outputs().into_iter().filter(|path| Some(path) != implib.as_ref());
        outputs.try_fold(false, |renewed, path| Some(self.sides.renew(&path, image)? || renewed))
    }

    /// Stage side outputs from the verified generation before publication.
    pub fn stage<'r, 'a, 'b>(
        self,
        par: &bald_par::Par,
        request: &'r LinkRequest<'a, 'b>,
    ) -> anyhow::Result<StagedArtifacts<'r, 'a, 'b>> {
        self.restore(par, request)?;
        Ok(StagedArtifacts { proof: self, request })
    }
    fn restore(&self, par: &bald_par::Par, request: &LinkRequest<'_, '_>) -> anyhow::Result<()> {
        let SideOutputProof::Restore(restore) = &self.status else { return Ok(()) };
        for (path, bytes) in self.maps.iter().filter(|(path, _)| restore.contains(path)) {
            let verified = bytes.verified().ok_or_else(|| anyhow::anyhow!("unverified PE replay artifact"))?;
            if bald_output_io::clone_artifact::<false>(path, &verified.source, request.output_transaction)?.is_some() {
                continue;
            }
            bald_output_io::write_artifact(par, path, verified.bytes(), request.output_transaction)?;
        }
        Ok(())
    }
}

pub struct StagedArtifacts<'r, 'a, 'b> {
    proof: Proof,
    request: &'r LinkRequest<'a, 'b>,
}
/// Only the deferred finish can certify the output and schedule its payload.
///
/// ```compile_fail,E0624
/// use bald_pe_relink_artifact::{PublishedArtifacts, Update};
/// fn split(published: PublishedArtifacts<'_, '_, '_>, cache: bald_input_cache_state::CacheRead<'_>) {
///     published.finish(cache, Update::Null);
/// }
/// ```
pub struct PublishedArtifacts<'r, 'a, 'b> {
    staged: StagedArtifacts<'r, 'a, 'b>,
    /// The side outputs this link staged, as it finished them.
    written: Vec<(PathBuf, MetadataIdentity)>,
}

impl<'r, 'a, 'b> StagedArtifacts<'r, 'a, 'b> {
    pub fn publish(self, par: &bald_par::Par) -> anyhow::Result<PublishedArtifacts<'r, 'a, 'b>> {
        let transaction = self.request.output_transaction;
        let written = (self.request.cache_side_outputs().into_iter())
            .filter_map(|path| settle_staged(transaction.resolve(&path)).map(|written| (path, written)))
            .collect();
        transaction.publish(par)?;
        Ok(PublishedArtifacts { staged: self, written })
    }
}
/// Of the file at `path`, less its change time: publication renames it.
fn identity(path: &Path) -> Option<MetadataIdentity> {
    stat_path(path).map(|(_, identity)| identity)
}
impl PublishedArtifacts<'_, '_, '_> {
    /// Prove a side output the patch wrote itself, such as an import
    /// library whose exports changed, as it now is.
    pub fn rewrote(&mut self, cache: CacheRead<'_>, path: &Path) -> bool {
        self.staged.proof.rewritten = true;
        self.staged.proof.refresh_rewritten(cache, path, &self.written)
    }

    /// Finish and schedule the manifest on the same link's input ledger.
    pub fn finish_deferred(self, context: &bald_input_load::InputContext<'_>, update: Update) -> bool {
        let cache = context.cache_read();
        let (finished, payload) = self.finish(cache, update);
        if let Some(payload) = payload {
            context.defer_before_cache(move |par, _| payload.save(par, cache));
        }
        finished
    }

    /// Certify only outputs this fast link deliberately restored or patched;
    /// with the replay payload to save once the build is released.
    fn finish(self, cache: CacheRead<'_>, update: Update) -> (bool, Option<PendingPayload>) {
        let Self { staged: StagedArtifacts { mut proof, request }, written } = self;
        // A proven null link leaves the payload's content manifest and image
        // digest unchanged. Retain that exact seal; only repairs need a write.
        if !proof.rewritten
            && (matches!(proof.status, SideOutputProof::Empty)
                || matches!(update, Update::Null) && matches!(proof.status, SideOutputProof::Sealed))
        {
            let renewed = proof.renew(request);
            return (renewed.is_some_and(|renewed| !renewed || proof.save(cache)), None);
        }
        let mut valid = true;
        if let SideOutputProof::Restore(restore) = &proof.status {
            for (path, bytes) in proof.maps.iter().filter(|(path, _)| restore.contains(path)) {
                valid &= bytes.bytes().is_some_and(|data| proof.sides.refresh_bytes(path, data));
            }
        }
        if matches!(update, Update::Pdb)
            && let Some(path) = &request.options.pdb
        {
            valid &= proof.refresh_rewritten(cache, path, &written);
        }
        let renewed = proof.renew(request);
        // A failed refresh must not publish identities captured before replay
        // (which may legitimately describe a then-missing map).
        if !valid || renewed.is_none() {
            return (false, None);
        }
        // Replacing image bytes does not change untouched side identities.
        // Keep their existing record; restored maps and patched PDBs need one.
        if matches!(proof.status, SideOutputProof::Restore(_) | SideOutputProof::Reseal)
            || matches!(update, Update::Pdb)
            || proof.rewritten
            || renewed == Some(true)
        {
            valid = proof.save(cache);
        }
        let pending = (valid && !proof.maps.is_empty())
            .then(|| {
                Some(PendingPayload {
                    cache: cache.cache_path()?.to_path_buf(),
                    generation: cache.loaded().map(|loaded| loaded.generation),
                    output: request.output().to_path_buf(),
                    payload: encode(&proof.maps, proof.args_hash)?,
                })
            })
            .flatten();
        (valid, pending)
    }
}

/// A fast link's replay payload. Its input manifest hashes what the link
/// read, which after a selection retry is every input (0.2 s for Debug
/// clang): save it once the build is released, with the link's notes.
struct PendingPayload {
    cache: PathBuf,
    generation: Option<[u8; 16]>,
    output: PathBuf,
    payload: Vec<u8>,
}
impl PendingPayload {
    fn belongs_to(&self, cache: CacheRead<'_>) -> bool {
        cache.cache_path() == Some(self.cache.as_path())
            && cache.output_path() == Some(self.output.as_path())
            && cache.loaded().map(|loaded| loaded.generation) == self.generation
    }
    fn save(self, par: &bald_par::Par, cache: CacheRead<'_>) {
        if self.belongs_to(cache)
            && let Some(manifest) = bald_relink_artifact::input_manifest(par, cache)
        {
            let _ = bald_relink_artifact::save_payload(par, &self.cache, &self.output, &self.payload, manifest);
        }
    }
}
/// Retire the old map generation before a full link can replace its image.
pub fn forget(context: &bald_input_load::InputContext<'_>) {
    bald_relink_artifact::forget(context);
}

/// Capture the full link's maps and side identities once its outputs are
/// committed. That waits for the build's release: hashing every input for
/// the manifest took Debug clang's link 0.17 s. The manifest still reads
/// the bytes this link mapped, so an input rebuilt since cannot pass for
/// what was linked, and a side output deleted or changed since the link
/// wrote it is not this link's: it leaves no proof.
pub fn record(context: &bald_input_load::InputContext<'_>, cache: CacheCommit<'_>, request: &LinkRequest<'_, '_>) {
    if !context.cache_read().is_enabled() {
        return;
    }
    let (paths, optional) = (request.cache_side_outputs(), request.optional_outputs());
    if paths.is_empty() {
        return;
    }
    let Some(path) = proof_path(cache.read()) else {
        return;
    };
    if std::fs::remove_file(&path).is_err() && path.exists() {
        bald_input_cache_state::veto_null(context.cache_recorder());
        return;
    }
    let output = request.output().to_owned();
    let maps: Vec<_> = request.map_files().map(Path::to_path_buf).collect();
    let args_hash = bald_input_cache_state::args_identity(cache.read()).map(|a| a.args_hash());
    let cache_path = cache.cache_path().map(Path::to_path_buf);
    let before: Vec<_> = (paths.iter())
        .map(|path| {
            let working = request.output_transaction.resolve(path);
            settle_staged(working.clone()).or_else(|| identity(&working))
        })
        .collect();
    // Deferred jobs run only after a commit, before the cache consumes the input notes the manifest is made of.
    context.defer_before_cache(move |par, context| {
        let record = || -> Result<(), Failure> {
            let (proof, payload) = prove(&paths, &before, || {
                args_hash.and_then(|args| {
                    cache_path
                        .as_deref()
                        .and_then(|base| capture(&paths, base, &maps, &optional))
                        // Without side outputs to restore, a payload tells a later
                        // link nothing, and sealing it hashes every input and the image.
                        .filter(|m| !m.is_empty())
                        .and_then(|m| encode(&m, args))
                })
            })
            .ok_or(Malformed)?;
            save_bytes(&path, &proof)?;
            if let (Some(cache), Some(payload)) = (cache_path, payload)
                && let Some(manifest) = bald_relink_artifact::record_manifest(par, context)
            {
                let _ = bald_relink_artifact::save_payload(par, &cache, &output, &payload, manifest);
            }
            Ok(())
        };
        if record().is_err() {
            let _ = std::fs::remove_file(&path);
        }
    });
}
