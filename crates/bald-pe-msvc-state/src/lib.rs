//! C2 rewrites its IPDB in place. Give it a private snapshot, and publish
//! both outputs through the same transaction as the PE image. The IOBJ
//! trailer is outside the COFF string table and is stripped before reuse.
pub mod debug;
pub mod image;
pub mod staged;
use anyhow::{Context, Result, ensure};
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_inputs::pair::{Candidate, Snapshot, Trailer};
use bald_pe_msvc_ltcg::reuse::{Inlinees, Reuse, compare};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

const DEBUG: u8 = 1 << 2;

#[derive(Default)]
pub struct Outputs {
    object: PathBuf,
    database: Option<PathBuf>,
    key: [u8; 8],
    previous: Option<Snapshot>,
    pub groups: Option<Vec<Vec<usize>>>,
    pub debug_database: Option<Vec<u8>>,
    pub candidate: Candidate,
    pub worker: Option<[u8; 16]>,
    pub disable_restore: bool,
    pub profile: Option<(u8, PathBuf)>,
}

impl Outputs {
    pub fn new(request: &LinkRequest<'_, '_>, machine: u16, inputs: &[PathBuf]) -> Result<Option<Self>> {
        let Some((object, database)) = request.options.ltcg_outputs(request.output()) else { return Ok(None) };
        for path in std::iter::once(&object).chain(&database) {
            ensure!(!inputs.contains(path), "LTCG output {} is also an input", path.display());
        }
        let [lo, hi] = machine.to_le_bytes();
        let flags = u8::from(request.common.shared)
            | u8::from(request.gc_sections) << 1
            | (u8::from(request.options.debug) * DEBUG)
            | u8::from(request.options.msvc_ltcg_out.is_some()) << 3
            // Keep private IPDBs separate even for identical ARM64 target versions.
            | u8::from(cfg!(all(windows, target_arch = "aarch64"))) << 4;
        let key = [b'B', b'L', b'T', b'C', 2, lo, hi, flags];
        Ok(Some(Self { object, database, key, ..Self::default() }))
    }

    fn digest(&self, base: Option<&Path>) -> Result<Option<[u8; 16]>> {
        let profile = self
            .profile
            .as_ref()
            .map(|(mode, path)| bald_c2_driver::profile::cache::incremental_cached(*mode, path, base))
            .transpose()?;
        let Some(worker) = self.worker else { return Ok(profile) };
        let mut hash = twox_hash::XxHash3_128::new();
        hash.write(b"MSVC explicit BC26");
        hash.write(&worker);
        if let Some(profile) = profile {
            hash.write(&profile);
        }
        Ok(Some(hash.finish_128().to_le_bytes()))
    }

    pub fn restore(
        &mut self,
        dir: &Path,
        debug: bool,
        key: Option<[u8; 16]>,
        base: Option<&Path>,
    ) -> Result<Option<Inlinees>> {
        let cache_debug =
            self.key[7] & DEBUG != 0 && base.is_some_and(|path| path.with_added_extension("c2groups").is_file());
        if !self.disable_restore
            && let Some(path) = &self.database
            && (self.profile.is_none() || self.object.is_file())
            && let Some((pair, mut object, database)) = Trailer::cached(
                &self.object,
                path,
                self.key,
                self.digest(base)?,
                key.filter(|_| self.key[7] & DEBUG == 0 || cache_debug),
                base,
            )
        {
            let database = if database.is_none() && cache_debug {
                self.groups = base.and_then(|path| debug::read(path, &object, &pair.bytes()[32..48]));
                if self.groups.is_none() {
                    // A damaged or stale groups cache is just a miss. Recheck
                    // this exact IPDB before using its full contents.
                    let Ok(db) = fs::read(path) else { return Ok(None) };
                    if twox_hash::XxHash3_128::oneshot(&db).to_le_bytes() != pair.bytes()[32..48] {
                        return Ok(None);
                    }
                    Some(db)
                } else {
                    None
                }
            } else {
                database
            };
            let Some(mut database) = database else {
                self.candidate.offer(pair, object, false);
                return Ok(None);
            };
            if database.len() < 24 {
                return Ok(None);
            }
            if key == Some(pair.selection()) && pair.selection() != [0; 16] {
                self.debug_database = debug.then_some(database);
                self.candidate.offer(pair, object, false);
                return Ok(None);
            }
            let inlinees = debug.then(|| Inlinees::prepare(&mut object)).flatten();
            // PGO can emit S_CALLERS. Such an object is safe to replay
            // unchanged but cannot be retagged for the incremental copier.
            let staged = !debug || inlinees.is_some();
            if staged {
                let Some(snapshot) = Snapshot::mark(pair, &mut object) else { return Ok(None) };
                let stamp = std::mem::replace(&mut database[10], 1);
                fs::write(dir.join("previous.iobj"), &object)?;
                fs::write(dir.join("generated.ipdb"), &database)?;
                self.previous = Some(snapshot);
                database[10] = stamp;
                snapshot.unmark(&mut object).ok().context("missing IOBJ timestamp")?;
            }
            if pair.selection() != [0; 16] {
                self.debug_database = debug.then_some(database);
                self.candidate.offer(pair, object, staged);
            }
            return Ok(inlinees);
        }
        Ok(None)
    }

    pub fn staged(&self) -> bool {
        self.previous.is_some()
    }

    pub fn publish(
        &self,
        par: &bald_par::Par,
        request: &LinkRequest<'_, '_>,
        dir: &Path,
        database: Option<&[u8]>,
        bytes: &[u8],
    ) -> Result<Option<Vec<u8>>> {
        if self.database.is_some()
            && database.is_none()
            && request.options.msvc_ltcg_out.is_none()
            && !self.object.is_file()
        {
            // No implicit artifact on a fresh /Gy- link. If an older one
            // exists, keep updating it even after the pair was invalidated.
            return Ok(None);
        }
        // An untouched database can still accompany changed constants.
        let prior = self.previous.filter(|_| {
            database.is_some_and(|db| db.get(10..12) == Some(&[1, 0])) && dir.join("previous.iobj").is_file()
        });
        // Rebind identical output without comparing symbols or rewriting the IPDB.
        let trailer = prior.map(|s| s.trailer);
        // C2 can rewrite the PGD even when it leaves the IPDB intact.
        let profile = if database.is_some() { self.digest(None)? } else { None };
        let new_selection = trailer.is_some_and(|old| {
            old.profile() != profile || self.candidate.selected.is_some_and(|key| key != old.selection())
        });
        let identical = trailer.is_some_and(|old| old.matches_object(bytes));
        if identical && !new_selection {
            return Ok(None);
        }
        let mut previous = None;
        let reuse = if identical {
            Reuse::UpdateObject
        } else {
            previous = prior.and_then(|s| s.read(dir));
            let release = !request.options.debug && request.options.msvc_ltcg_out.is_none();
            previous.as_ref().map_or(Reuse::Invalidate, |old| compare(old, bytes, release))
        };
        let bytes = if reuse == Reuse::KeepPair {
            if !new_selection {
                return Ok(previous);
            }
            // C2 can permute symbols when copying. Rebind the original
            // slots to the new selection and leave the IPDB unchanged.
            let original = previous.as_deref().context("missing previous MSVC LTCG object")?;
            if !trailer.is_some_and(|old| old.matches_object(original)) {
                return Ok(previous);
            }
            original
        } else {
            bytes
        };
        let selected = self.candidate.selected.unwrap_or_default();
        let transaction = request.output_transaction;
        let mut file = bald_output_io::create_artifact(par, &self.object, transaction)?;
        file.write_all(bytes).with_context(|| format!("writing {}", self.object.display()))?;
        if let Some(old) = trailer {
            // Keep the last IPDB. A changed layout or function body gets
            // a plain, replayable object without a cache signature. The
            // next incremental link will start fresh in that case.
            if reuse != Reuse::Invalidate {
                file.write_all(old.bind(profile, bytes, selected).bytes())?;
            }
        } else if let (Some(path), Some(data)) = (&self.database, database) {
            if request.options.msvc_ltcg.is_none() || self.worker.is_some() || self.profile.is_some() {
                file.write_all(Trailer::new_profiled(self.key, bytes, data, selected, profile).bytes())?;
            }
            bald_output_io::write_artifact(par, path, data, transaction)?;
        }
        Ok(previous)
    }
}

#[cfg(test)]
mod tests {
    use super::{Outputs, Trailer, fs};

    #[test]
    fn reuse_requires_a_matching_query_and_compatible_compiler() {
        let dir = tempfile::tempdir().unwrap();
        let object = dir.path().join("out.iobj");
        let database = dir.path().join("out.ipdb");
        let key = *b"BLTC2x64";
        let bytes = b"compiler output";
        let data = [0; 24];
        let pair = Trailer::new(key, bytes, &data, [7; 16]);
        fs::write(&object, [bytes.as_slice(), pair.bytes()].concat()).unwrap();
        fs::write(&database, data).unwrap();
        let restore = || {
            let mut state =
                Outputs { object: object.clone(), database: Some(database.clone()), key, ..Outputs::default() };
            state.restore(dir.path(), false, None, None).unwrap();
            state
        };
        assert!(restore().candidate.replay().is_none());
        let mut state = restore();
        assert_eq!(state.candidate.unchanged(dir.path(), &[7; 16]).unwrap(), [1]);
        assert!(state.candidate.unchanged(dir.path(), &[7; 16]).is_err());
        assert_eq!(state.candidate.replay().unwrap(), bytes);
        assert!(state.candidate.replay().is_none());
        let mut state = restore();
        assert_eq!(state.candidate.unchanged(dir.path(), &[6; 16]).unwrap(), [0]);
        assert!(state.candidate.replay().is_none());
        let mut state = restore();
        fs::remove_file(dir.path().join("previous.iobj")).unwrap();
        assert_eq!(state.candidate.unchanged(dir.path(), &[7; 16]).unwrap(), [0]);
        assert!(state.candidate.replay().is_none());
    }
}
