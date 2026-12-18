//! C2 rewrites its IPDB in place. Give it a private snapshot, and publish
//! both outputs through the same transaction as the PE image. The IOBJ
//! trailer is outside the COFF string table and is stripped before reuse.
use anyhow::{Context, Result, ensure};
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_ltcg::reuse::{Inlinees, Reuse, compare};
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use twox_hash::XxHash3_128;

const TRAILER: usize = 48;

// Mark private input stamps. C2 writes a fresh stamp on output but can
// leave its input IPDB untouched when it declines incremental generation.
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
    previous: Option<[u8; TRAILER]>,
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
            | u8::from(request.options.msvc_ltcg_out.is_some()) << 3;
        let key = [b'B', b'L', b'T', b'C', 1, lo, hi, flags];
        Ok(Some(Self { object, database, key, previous: None }))
    }

    fn trailer(&self, object: &[u8], database: &[u8]) -> [u8; TRAILER] {
        let mut bytes = [0; TRAILER];
        bytes[..8].copy_from_slice(&self.key);
        bytes[8..16].copy_from_slice(&(database.len() as u64).to_le_bytes());
        bytes[16..32].copy_from_slice(&XxHash3_128::oneshot(object).to_le_bytes());
        bytes[32..].copy_from_slice(&XxHash3_128::oneshot(database).to_le_bytes());
        bytes
    }

    fn snapshot(&mut self) -> Option<(Vec<u8>, Vec<u8>)> {
        let database = self.database.as_ref()?;
        let regular_size = |path: &Path| {
            let meta = fs::symlink_metadata(path).ok()?;
            (meta.is_file() && meta.len() <= u64::from(u32::MAX)).then_some(meta.len())
        };
        let length = regular_size(&self.object)?.checked_sub(TRAILER as u64)?;
        let mut file = File::open(&self.object).ok()?;
        file.seek(SeekFrom::Start(length)).ok()?;
        let mut trailer = [0; TRAILER];
        file.read_exact(&mut trailer).ok()?;
        if trailer[..8] != self.key || trailer[8..16] != regular_size(database)?.to_le_bytes() {
            return None;
        }
        file.rewind().ok()?;
        let mut bytes = Vec::with_capacity(length as usize);
        file.take(length).read_to_end(&mut bytes).ok()?;
        let data = fs::read(database).ok()?;
        if self.trailer(&bytes, &data) != trailer {
            return None;
        }
        self.previous = Some(trailer);
        Some((bytes, data))
    }

    pub(super) fn restore(&mut self, dir: &Path, debug: bool) -> Result<Option<Inlinees>> {
        if let Some((mut object, mut database)) = self.snapshot() {
            let stamp = if bald_coff_archive::is_bigobj(&object) { 8 } else { 4 };
            if database.len() < 24 || object.len() < stamp + 4 {
                return Ok(None);
            }
            let inlinees = if debug {
                let Some(inlinees) = Inlinees::prepare(&mut object) else { return Ok(None) };
                Some(inlinees)
            } else {
                None
            };
            object[stamp + 2] = 1;
            database[10] = 1;
            // A helper that selects no IR must never return an old object.
            fs::write(dir.join("previous.iobj"), &object)?;
            fs::write(dir.join("generated.ipdb"), database)?;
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
        let digest = prior.map(|_| XxHash3_128::oneshot(bytes).to_le_bytes());
        if let (Some(old), Some(hash)) = (&prior, digest)
            && old[16..32] == hash
        {
            return Ok(None);
        }
        let previous = prior.and_then(|_| fs::read(dir.join("previous.iobj")).ok());
        let release = !request.options.debug && request.options.msvc_ltcg_out.is_none();
        let reuse = previous.as_ref().map_or(Reuse::Invalidate, |old| compare(old, bytes, release));
        if reuse == Reuse::KeepPair {
            return Ok(previous);
        }
        let transaction = request.output_transaction;
        let mut file = bald_output_io::create_artifact(par, &self.object, transaction)?;
        file.write_all(bytes).with_context(|| format!("writing {}", self.object.display()))?;
        if let (Some(mut old), Some(hash)) = (prior, digest) {
            // Keep the last IPDB. A changed layout or function body gets
            // a plain, replayable object without a cache signature. The
            // next incremental link will start fresh in that case.
            if reuse == Reuse::UpdateObject {
                old[16..32].copy_from_slice(&hash);
                file.write_all(&old)?;
            }
        } else if let (Some(path), Some(data)) = (&self.database, database) {
            if request.options.msvc_ltcg.is_none() {
                file.write_all(&self.trailer(bytes, data))?;
            }
            bald_output_io::write_artifact(par, path, data, transaction)?;
        }
        Ok(previous)
    }
}

#[cfg(test)]
mod tests {
    use super::{Outputs, fs};

    #[test]
    fn rejects_partial_changed_and_incompatible_pairs() {
        let dir = tempfile::tempdir().unwrap();
        let object = dir.path().join("out.iobj");
        let db = dir.path().join("out.ipdb");
        let mut state =
            Outputs { object: object.clone(), database: Some(db.clone()), key: *b"BLTC1x64", previous: None };
        let trailer = state.trailer(b"coff", b"database");
        let mut bytes = [b"coff".as_slice(), &trailer].concat();
        fs::write(&object, &bytes).unwrap();
        assert!(state.snapshot().is_none());
        fs::write(&db, b"database").unwrap();
        assert_eq!(state.snapshot(), Some((b"coff".to_vec(), b"database".to_vec())));
        state.key[7] ^= 1;
        assert!(state.snapshot().is_none());
        state.key[7] ^= 1;
        fs::write(&db, b"databas!").unwrap();
        assert!(state.snapshot().is_none());
        fs::write(&db, b"database").unwrap();
        bytes[0] ^= 1;
        fs::write(&object, &bytes).unwrap();
        assert!(state.snapshot().is_none());
        fs::write(&object, b"coff").unwrap();
        assert!(state.snapshot().is_none());
    }
}
