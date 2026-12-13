//! Test-time immutable snapshots of the final ELF linker command.
//!
//! Prepare before the real link and seal after success. Keep the returned
//! manifest digest separately. Replay consults only the snapshot directory.
//! This checks input provenance and integrity, never linker output semantics.
#![forbid(unsafe_code)]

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

fn driver_digest(path: &Path) -> io::Result<String> {
    let mut driver = File::open(path)?;
    if !driver.metadata()?.is_file() {
        return Err(invalid("expected a linker executable"));
    }
    let mut hash = Sha256::new();
    let mut buffer = vec![0; 65536];
    loop {
        let n = driver.read(&mut buffer)?;
        if n == 0 {
            return Ok(hex(&hash.finalize()));
        }
        hash.update(&buffer[..n]);
    }
}

fn read(path: &Path) -> io::Result<Vec<u8>> {
    if !path.metadata()?.is_file() {
        return Err(invalid(format!("not a regular file: {}", path.display())));
    }
    fs::read(path)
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
        let link = inventory_with(&self.cwd, &argv, |path| {
            let result = read(path);
            files.push(Observation { path: path.into(), sha256: result.as_ref().ok().map(|bytes| digest(bytes)) });
            result
        })
        .map_err(io::Error::other)?;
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

fn store(dir: &Path, written: &mut BTreeSet<String>, hash: &str, data: &[u8]) -> io::Result<()> {
    if written.insert(hash.into()) {
        File::create_new(dir.join(hash))?.write_all(data)?;
    }
    Ok(())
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
            match (read(&row.path), &row.sha256) {
                (Err(e), None) if e.kind() == io::ErrorKind::NotFound => {}
                (Ok(bytes), Some(hash)) if digest(&bytes) == *hash => store(dir, &mut written, hash, &bytes)?,
                _ => return Err(invalid(format!("input or search result changed: {}", row.path.display()))),
            }
        }
        let output = read(&self.output)?;
        manifest.output_sha256 = digest(&output);
        store(dir, &mut written, &manifest.output_sha256, &output)?;
        let bytes = serde_json::to_vec_pretty(manifest)?;
        File::create_new(dir.join("manifest.json"))?.write_all(&bytes)?;
        Ok(digest(&bytes))
    }
}

fn hash_name(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_hexdigit())
}

fn verified_file(path: &Path, expected: &str) -> io::Result<Vec<u8>> {
    if !hash_name(expected) || !path.symlink_metadata()?.is_file() {
        return Err(invalid("expected a regular file and SHA-256 digest"));
    }
    let bytes = fs::read(path)?;
    if digest(&bytes) != expected {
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
