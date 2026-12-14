//! Offline deletion trials for regression cases. A derived manifest is
//! synthetic evidence and never replaces the actual compiler capture.
use crate::{
    Manifest, Observation, Record, Replay, blob, digest, files::Capture, invalid, ordinary, replay, verified_file,
};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::Path;
use std::rc::Rc;

pub struct Frozen {
    blobs: Rc<BTreeMap<String, Vec<u8>>>,
    files: BTreeMap<OsString, Option<String>>,
    manifest: Manifest,
    pub replay: Replay,
}

impl Frozen {
    pub fn load(source: &Capture) -> io::Result<Self> {
        let dir = source.directory();
        let replay = replay(dir, source.pin())?;
        let manifest: Manifest = serde_json::from_slice(&verified_file(&dir.join("manifest.json"), source.pin())?)?;
        let files = manifest.files.iter().map(|row| (row.path.clone().into_os_string(), row.sha256.clone())).collect();
        let mut blobs = BTreeMap::new();
        for hash in manifest.files.iter().filter_map(|row| row.sha256.as_ref()) {
            if !blobs.contains_key(hash) {
                blobs.insert(hash.clone(), blob(dir, hash)?);
            }
        }
        Ok(Self { blobs: Rc::new(blobs), files, manifest, replay })
    }

    /// Recompute lookup order with the same parser, including missing
    /// candidates. Never treat a new lookup as evidence of absence.
    pub fn trial(&self, words: &[String]) -> io::Result<Self> {
        let original = &self.manifest;
        let prefix = if original.record.argv.first().is_some_and(|s| s == "--flavor") { 2 } else { 0 };
        let mut argv = original.record.argv[..prefix].to_vec();
        argv.extend_from_slice(words);
        let record =
            Record { cwd: original.record.cwd.clone(), environment: original.record.environment.clone(), argv };
        let mut files = Vec::new();
        let (invocation, _) = ordinary(&record, &record.arguments(&original.driver)?, &mut |path| {
            let sha256 = self.files.get(path.as_os_str()).ok_or_else(|| invalid("new lookup"))?.clone();
            files.push(Observation { path: path.to_owned(), sha256: sha256.clone() });
            match sha256 {
                Some(hash) => Ok(self.blobs[&hash].clone()),
                None => Err(io::ErrorKind::NotFound.into()),
            }
        })?;
        let old = &self.replay.invocation;
        if invocation.expanded != words || invocation.driver != old.driver || invocation.output != old.output {
            return Err(invalid("changed driver, expansion or output"));
        }
        let mut inputs = old.inputs.iter();
        for input in &invocation.inputs {
            if !inputs.any(|prior| prior.path.as_os_str() == input.path.as_os_str()) {
                return Err(invalid("new or reordered input"));
            }
        }
        let manifest = Manifest {
            version: original.version,
            driver: original.driver.clone(),
            driver_sha256: original.driver_sha256.clone(),
            output_sha256: original.output_sha256.clone(),
            unchecked: invocation.unchecked.clone(),
            record,
            files,
        };
        let replay = Replay {
            environment: self.replay.environment.clone(),
            driver_sha256: original.driver_sha256.clone(),
            image: self.replay.image.clone(),
            invocation,
        };
        Ok(Self { blobs: self.blobs.clone(), files: self.files.clone(), manifest, replay })
    }

    /// Store only the surviving blobs. Return the new pin after a normal,
    /// fully ordered replay has authenticated the derived bundle.
    pub fn write(&self, out: &Path) -> io::Result<String> {
        fs::create_dir(out)?;
        let hashes = self.manifest.files.iter().filter_map(|row| row.sha256.as_ref());
        for hash in hashes.collect::<std::collections::BTreeSet<_>>() {
            fs::write(out.join(hash), &self.blobs[hash])?;
        }
        fs::write(out.join(&self.manifest.output_sha256), &self.replay.image)?;
        let bytes = serde_json::to_vec_pretty(&self.manifest)?;
        let pin = digest(&bytes);
        fs::write(out.join("manifest.json"), bytes)?;
        replay(out, &pin)?;
        Ok(pin)
    }
}
