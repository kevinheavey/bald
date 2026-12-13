//! Test-time immutable snapshots of the final ELF linker command.
//!
//! Prepare before the real link and seal after success. Keep the returned
//! manifest digest separately. Replay consults only the snapshot directory.
//! This checks input provenance and integrity, never linker output semantics.
#![forbid(unsafe_code)]
pub mod files;

use bald_validate_invocation::{Invocation, capture_with, inventory_with};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

const VERSION: u32 = 1;

/// The compiler protocol recorded by scripts/capture-linker-invocation.py.
pub const COMPILER_ENV: &[&str] = &[
    "COLLECT_GCC",
    "COLLECT_GCC_OPTIONS",
    "COLLECT_LTO_WRAPPER",
    "COMPILER_PATH",
    "GCC_EXEC_PREFIX",
    "LIBRARY_PATH",
    "OFFLOAD_TARGET_DEFAULT",
    "OFFLOAD_TARGET_NAMES",
];

/// Exact JSON fields emitted by the compiler capture shim. The actual
/// linker executable path is supplied separately because the shim omits it.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub cwd: PathBuf,
    pub argv: Vec<String>,
    pub environment: BTreeMap<String, String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    path: PathBuf,
    /// None means this candidate was explicitly observed missing.
    sha256: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    version: u32,
    record: Record,
    driver: PathBuf,
    driver_sha256: String,
    files: Vec<Observation>,
    unchecked: Vec<String>,
    output_sha256: String,
}

pub struct Prepared {
    manifest: Manifest,
    output: PathBuf,
}

pub struct Replay {
    pub invocation: Invocation,
    pub environment: BTreeMap<String, String>,
    pub driver_sha256: String,
    pub image: Vec<u8>,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut name = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(name, "{b:02x}").unwrap();
    }
    name
}

fn digest(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn stream(path: &Path, mut consume: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<String> {
    if !path.metadata()?.is_file() {
        return Err(invalid(format!("not a regular file: {}", path.display())));
    }
    let mut file = File::open(path)?;
    let mut hash = Sha256::new();
    let mut buffer = vec![0; 65536];
    loop {
        let n = file.read(&mut buffer)?;
        if n == 0 {
            return Ok(hex(&hash.finalize()));
        }
        hash.update(&buffer[..n]);
        consume(&buffer[..n])?;
    }
}

fn driver_digest(path: &Path) -> io::Result<String> {
    stream(path, |_| Ok(()))
}

// Only for discovering paths before the link. ELF inputs and regular
// archives introduce no additional paths. Retain a prefix only if it
// contains a NUL (so it cannot be a valid response file). Keep all thin
// archives, scripts and text intact. Always hash every byte.
fn observe(path: &Path, files: &mut Vec<Observation>) -> io::Result<Vec<u8>> {
    let mut data = Vec::new();
    let mut binary = false;
    let hash = stream(path, |chunk| {
        if !binary {
            let prefix = &chunk[..128.min(chunk.len())];
            binary = data.is_empty()
                && prefix.contains(&0)
                && (prefix.starts_with(b"\x7fELF") || prefix.starts_with(b"!<arch>\n"));
            data.extend_from_slice(if binary { prefix } else { chunk });
        }
        Ok(())
    });
    files.push(Observation { path: path.into(), sha256: hash.as_ref().ok().cloned() });
    hash.map(|_| data)
}

impl Record {
    fn arguments(&self, driver: &Path) -> io::Result<Vec<OsString>> {
        if self.environment.keys().any(|name| !COMPILER_ENV.contains(&name.as_str())) {
            return Err(invalid("unexpected environment key in compiler record"));
        }
        if !driver.is_absolute() || !self.cwd.is_absolute() {
            return Err(invalid("expected absolute driver and working directory paths"));
        }
        Ok(std::iter::once(driver.as_os_str().to_owned()).chain(self.argv.iter().map(OsString::from)).collect())
    }

    /// The caller identifies the actual executable and its argv[0] spelling.
    /// Keep the working tree unchanged from this call through seal().
    pub fn prepare(self, driver: &Path) -> io::Result<Prepared> {
        let argv = self.arguments(driver)?;
        let mut files = Vec::new();
        let link = inventory_with(&self.cwd, &argv, |path| observe(path, &mut files)).map_err(io::Error::other)?;
        // An unexpanded script can introduce more files than we observed.
        for input in &link.inputs {
            if !input.bytes.starts_with(b"\x7fELF")
                && !input.bytes.starts_with(b"!<arch>\n")
                && !input.bytes.starts_with(b"!<thin>\n")
            {
                return Err(invalid(format!("unresolved input format: {}", input.path.display())));
            }
        }
        let manifest = Manifest {
            version: VERSION,
            record: self,
            driver: driver.into(),
            driver_sha256: driver_digest(driver)?,
            files,
            unchecked: link.unchecked,
            output_sha256: String::new(),
        };
        Ok(Prepared { manifest, output: link.output })
    }
}

impl Prepared {
    /// Accept a successful result, rechecking every earlier absence as well
    /// as the bytes actually copied. Publish the manifest last in a new dir.
    pub fn seal(mut self, dir: &Path) -> io::Result<String> {
        let manifest = &mut self.manifest;
        if driver_digest(&manifest.driver)? != manifest.driver_sha256 {
            return Err(invalid("linker changed during capture"));
        }
        fs::create_dir(dir)?;
        let mut written = BTreeSet::new();
        for row in &manifest.files {
            let Some(expected) = &row.sha256 else {
                if !row.path.metadata().is_err_and(|e| e.kind() == io::ErrorKind::NotFound) {
                    return Err(invalid(format!("search result changed: {}", row.path.display())));
                }
                continue;
            };
            // Recheck duplicates too. Only the first copy needs storage.
            let mut dest = written.insert(expected).then(|| File::create_new(dir.join(expected))).transpose()?;
            let actual = stream(&row.path, |data| dest.as_mut().map_or(Ok(()), |f| f.write_all(data)))?;
            if &actual != expected {
                return Err(invalid(format!("input changed: {}", row.path.display())));
            }
        }
        // The output's digest is unknown until its last byte has been copied.
        let pending = dir.join("output.tmp");
        let mut output = File::create_new(&pending)?;
        manifest.output_sha256 = stream(&self.output, |data| output.write_all(data))?;
        drop(output);
        if written.contains(&manifest.output_sha256) {
            fs::remove_file(pending)?;
        } else {
            fs::rename(pending, dir.join(&manifest.output_sha256))?;
        }
        let bytes = serde_json::to_vec_pretty(manifest)?;
        File::create_new(dir.join("manifest.json"))?.write_all(&bytes)?;
        Ok(digest(&bytes))
    }
}

fn hash_name(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_hexdigit())
}

fn verified_file(path: &Path, expected: &str) -> io::Result<Vec<u8>> {
    let metadata = path.symlink_metadata()?;
    if !hash_name(expected) || !metadata.is_file() {
        return Err(invalid("expected a regular file and SHA-256 digest"));
    }
    let mut bytes = Vec::new();
    let size = usize::try_from(metadata.len()).map_err(|_| invalid("snapshot exceeds address space"))?;
    bytes.try_reserve_exact(size).map_err(io::Error::other)?;
    if stream(path, |data| bytes.write_all(data))? != expected {
        return Err(invalid(format!("SHA-256 mismatch: {}", path.display())));
    }
    Ok(bytes)
}

fn blob(dir: &Path, hash: &str) -> io::Result<Vec<u8>> {
    if !hash_name(hash) {
        return Err(invalid("invalid blob name"));
    }
    // A missing blob must never turn into a negative path observation.
    verified_file(&dir.join(hash), hash).map_err(|why| invalid(format!("blob {hash}: {why}")))
}

/// Verify an independently pinned bundle. The old cwd and paths are lookup
/// keys only. Consume observations in order to distinguish missing evidence
/// from an observed absence, and to detect added or skipped lookups.
pub fn replay(dir: &Path, expected: &str) -> io::Result<Replay> {
    let bytes = verified_file(&dir.join("manifest.json"), expected)?;
    let manifest: Manifest = serde_json::from_slice(&bytes)?;
    if manifest.version != VERSION || !hash_name(&manifest.driver_sha256) {
        return Err(invalid("unsupported snapshot version or malformed driver digest"));
    }
    let argv = manifest.record.arguments(&manifest.driver)?;
    let mut files = manifest.files.into_iter();
    let read = |path: &Path| {
        let row = files
            .next()
            .filter(|row| row.path.as_os_str() == path.as_os_str())
            .ok_or_else(|| invalid(format!("unrecorded lookup: {}", path.display())))?;
        match row.sha256 {
            Some(hash) => blob(dir, &hash),
            None => Err(io::ErrorKind::NotFound.into()),
        }
    };
    let invocation = if manifest.unchecked.is_empty() {
        capture_with(&manifest.record.cwd, &argv, read)
    } else {
        inventory_with(&manifest.record.cwd, &argv, read)
    }
    .map_err(io::Error::other)?;
    if files.next().is_some() || invocation.unchecked != manifest.unchecked {
        return Err(invalid("unexpected file observations or different output options"));
    }
    Ok(Replay {
        invocation,
        environment: manifest.record.environment,
        driver_sha256: manifest.driver_sha256,
        image: blob(dir, &manifest.output_sha256)?,
    })
}
