//! C2 rewrites its IPDB in place. Give it a private snapshot, and publish
//! both outputs through the same transaction as the PE image. The IOBJ
//! trailer is outside the COFF string table and is stripped before reuse.
use anyhow::{Context, Result, ensure};
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_inputs::pair::{Snapshot, Trailer};
use bald_pe_msvc_ltcg::reuse::{Inlinees, Reuse, compare};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

pub(super) fn database(dir: &Path) -> Result<Option<Vec<u8>>> {
    match fs::read(dir.join("generated.ipdb")) {
        Ok(data) => Ok(Some(data)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).context("reading incremental LTCG database"),
    }
}

pub(super) struct Outputs {
    object: PathBuf,
    database: Option<PathBuf>,
    key: [u8; 8],
    previous: Option<Snapshot>,
    selected: Option<[u8; 16]>,
    verified: Option<Vec<u8>>,
}

impl Outputs {
    pub(super) fn new(request: &LinkRequest<'_, '_>, machine: u16, inputs: &[PathBuf]) -> Result<Option<Self>> {
        let Some((object, database)) = request.options.ltcg_outputs(request.output()) else { return Ok(None) };
        for path in std::iter::once(&object).chain(&database) {
            ensure!(!inputs.contains(path), "LTCG output {} is also an input", path.display());
        }
        let [lo, hi] = machine.to_le_bytes();
        let flags = u8::from(request.common.shared)
            | u8::from(request.gc_sections) << 1
            | u8::from(request.options.debug) << 2
            | u8::from(request.options.msvc_ltcg_out.is_some()) << 3
            // Keep private IPDBs separate even for identical ARM64 target versions.
            | u8::from(cfg!(all(windows, target_arch = "aarch64"))) << 4;
        let key = [b'B', b'L', b'T', b'C', 2, lo, hi, flags];
        Ok(Some(Self { object, database, key, previous: None, selected: None, verified: None }))
    }

    // C2 asks only after selecting its live inputs. An older companion
    // never asks and therefore cannot claim a reusable selection.
    pub(super) fn unchanged(&mut self, dir: &Path, key: &[u8]) -> Result<Vec<u8>> {
        ensure!(self.selected.is_none(), "duplicate MSVC LTCG selection fingerprint");
        let key = key.try_into().context("invalid MSVC LTCG selection fingerprint")?;
        self.selected = Some(key);
        // A compiler version mismatch removes the staged files.
        let hit = self.verified.is_some()
            && self.previous.is_some_and(|old| old.trailer.selection() == key)
            && dir.join("previous.iobj").is_file();
        if !hit {
            self.verified = None;
        }
        Ok(vec![u8::from(hit)])
    }

    pub(super) fn replay(&mut self) -> Option<Vec<u8>> {
        let object = self.verified.take();
        self.selected?;
        object
    }

    pub(super) fn restore(&mut self, dir: &Path, debug: bool) -> Result<Option<Inlinees>> {
        if let Some(path) = &self.database
            && let Some((pair, mut object, mut database)) = Trailer::read(&self.object, path, self.key)
        {
            if database.len() < 24 {
                return Ok(None);
            }
            let inlinees = if debug {
                let Some(inlinees) = Inlinees::prepare(&mut object) else { return Ok(None) };
                Some(inlinees)
            } else {
                None
            };
            // Mark private input stamps. C2 writes a fresh stamp on output but can
            // leave its input IPDB untouched when it declines incremental generation.
            let Some(snapshot) = Snapshot::mark(pair, &mut object) else { return Ok(None) };
            database[10] = 1;
            // A helper that selects no IR must never return an old object.
            fs::write(dir.join("previous.iobj"), &object)?;
            fs::write(dir.join("generated.ipdb"), database)?;
            self.previous = Some(snapshot);
            if !debug && pair.selection() != [0; 16] {
                // Keep the already checked bytes until selection finishes.
                // On a hit even an external companion need not copy them back.
                snapshot.unmark(&mut object).context("missing IOBJ timestamp")?;
                self.verified = Some(object);
            }
            return Ok(inlinees);
        }
        Ok(None)
    }

    pub(super) fn publish(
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
        // C2 can leave its input database untouched when it copies every
        // function or declines incremental codegen. Neither implies the
        // output object is unchanged. In particular, constants can change.
        let prior = self.previous.filter(|_| {
            database.is_some_and(|db| db.get(10..12) == Some(&[1, 0])) && dir.join("previous.iobj").is_file()
        });
        // A different input (even a compiler timestamp change) can
        // produce identical output. In that case update the selection
        // without rechecking the COFF symbol order or rewriting the IPDB.
        let trailer = prior.map(|s| s.trailer);
        let new_selection = self.selected.zip(trailer).is_some_and(|(key, old)| key != old.selection());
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
        let selected = self.selected.unwrap_or_default();
        let transaction = request.output_transaction;
        let mut file = bald_output_io::create_artifact(par, &self.object, transaction)?;
        file.write_all(bytes).with_context(|| format!("writing {}", self.object.display()))?;
        if let Some(old) = trailer {
            // Keep the last IPDB. A changed layout or function body gets
            // a plain, replayable object without a cache signature. The
            // next incremental link will start fresh in that case.
            if reuse != Reuse::Invalidate {
                file.write_all(old.with_object(bytes, selected).bytes())?;
            }
        } else if let (Some(path), Some(data)) = (&self.database, database) {
            if request.options.msvc_ltcg.is_none() {
                file.write_all(Trailer::new(self.key, bytes, data, selected).bytes())?;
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
            let mut state = Outputs {
                object: object.clone(),
                database: Some(database.clone()),
                key,
                previous: None,
                selected: None,
                verified: None,
            };
            state.restore(dir.path(), false).unwrap();
            state
        };
        assert!(restore().replay().is_none());
        let mut state = restore();
        assert_eq!(state.unchanged(dir.path(), &[7; 16]).unwrap(), [1]);
        assert!(state.unchanged(dir.path(), &[7; 16]).is_err());
        assert_eq!(state.replay().unwrap(), bytes);
        assert!(state.replay().is_none());
        let mut state = restore();
        assert_eq!(state.unchanged(dir.path(), &[6; 16]).unwrap(), [0]);
        assert!(state.replay().is_none());
        let mut state = restore();
        fs::remove_file(dir.path().join("previous.iobj")).unwrap();
        assert_eq!(state.unchanged(dir.path(), &[7; 16]).unwrap(), [0]);
        assert!(state.replay().is_none());
    }
}
