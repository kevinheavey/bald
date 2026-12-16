//! Test-time immutable snapshots of the final ELF linker command.
//!
//! Prepare before the real link and seal after success. Keep the returned
//! manifest digest separately. Replay consults only the snapshot directory.
//! This checks input provenance and integrity, never linker output semantics.
#![forbid(unsafe_code)]
pub mod files;
pub mod members;
pub mod reduction;
#[cfg(target_os = "linux")]
mod watch;

use bald_validate_invocation::{Invocation, inventory_with};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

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

/// The edit harness sets this to zero to keep wall-clock measurements
/// from changing which incremental paths are attempted.
pub const EDIT_SPACING: &str = "BALD_INTERNAL_REPLACE_SPACING";

fn compiler_setting(name: &str, value: &str) -> bool {
    COMPILER_ENV.contains(&name) || (name == EDIT_SPACING && value == "0")
}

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
    /// Require the field even for a missing candidate. Serde otherwise
    /// treats an absent Option field as an explicitly recorded null.
    #[serde(deserialize_with = "Deserialize::deserialize")]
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

/// These two settings are used only by the LLVM driver adapter. Ordinary
/// compiler snapshots retain the existing COMPILER_ENV allowlist.
pub const LLVM_ENV: &[&str] = &["BALD_LLVM_PLUGIN", "LD_LIBRARY_PATH"];

/// Derive all input lookups and ordered auxiliary output paths from the
/// original arguments. The reader is the sole source of input bytes.
pub type Discover =
    fn(&Record, &[OsString], &mut dyn FnMut(&Path) -> io::Result<Vec<u8>>) -> io::Result<(Invocation, Vec<PathBuf>)>;

pub struct Prepared {
    #[cfg(target_os = "linux")]
    watches: watch::Watches,
    generations: Vec<(PathBuf, Generation)>,
    sidecars: Vec<PathBuf>,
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

/// SHA-256 in the hexadecimal form used by the pinned snapshot format.
pub fn digest(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

// Local capture guard only. Device/inode and times must never become replay
// requirements. Reads change atime; ctime detects writes that restore mtime.
#[derive(PartialEq)]
struct Generation {
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
    modified: Option<std::time::SystemTime>,
    length: u64,
}

impl From<fs::Metadata> for Generation {
    fn from(m: fs::Metadata) -> Self {
        #[cfg(unix)]
        use std::os::unix::fs::MetadataExt;
        Self {
            #[cfg(unix)]
            identity: (m.dev(), m.ino(), m.ctime(), m.ctime_nsec()),
            modified: m.modified().ok(),
            length: m.len(),
        }
    }
}

fn changed(path: &Path) -> io::Error {
    invalid(format!("file generation changed during capture: {}", path.display()))
}

fn stream(path: &Path, consume: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<String> {
    read_generation(path, consume).map(|(hash, _)| hash)
}

fn read_generation(path: &Path, mut consume: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<(String, Generation)> {
    let metadata = path.metadata()?;
    if !metadata.is_file() {
        return Err(invalid(format!("not a regular file: {}", path.display())));
    }
    let before = Generation::from(metadata);
    // Only a missing initial lookup is evidence of a search miss.
    let mut file = File::open(path).map_err(|e| if e.kind() == io::ErrorKind::NotFound { changed(path) } else { e })?;
    if Generation::from(file.metadata()?) != before {
        return Err(changed(path));
    }
    let mut hash = Sha256::new();
    let mut buffer = vec![0; 65536];
    loop {
        let n = file.read(&mut buffer)?;
        if n == 0 {
            if Generation::from(file.metadata()?) != before {
                return Err(changed(path));
            }
            return Ok((hex(&hash.finalize()), before));
        }
        hash.update(&buffer[..n]);
        consume(&buffer[..n])?;
    }
}

// For ordinary path discovery before the link, ELF inputs and regular
// archives introduce no additional paths. Retain a prefix only if it
// contains a NUL (so it cannot be a valid response file). Keep all thin
// archives, scripts and text intact. Always hash every byte.
fn observe(
    path: &Path,
    files: &mut Vec<Observation>,
    generations: &mut Vec<(PathBuf, Generation)>,
    prefix_only: bool,
) -> io::Result<Vec<u8>> {
    let mut data = Vec::new();
    let mut binary = false;
    let hash = read_generation(path, |chunk| {
        if !binary {
            let prefix = &chunk[..128.min(chunk.len())];
            binary = prefix_only
                && data.is_empty()
                && prefix.contains(&0)
                && (prefix.starts_with(b"\x7fELF") || prefix.starts_with(b"!<arch>\n"));
            data.extend_from_slice(if binary { prefix } else { chunk });
        }
        Ok(())
    })
    .map(|(hash, generation)| {
        generations.push((path.to_owned(), generation));
        hash
    });
    files.push(Observation { path: path.into(), sha256: hash.as_ref().ok().cloned() });
    hash.map(|_| data)
}

fn ordinary(
    record: &Record,
    argv: &[OsString],
    read: &mut dyn FnMut(&Path) -> io::Result<Vec<u8>>,
) -> io::Result<(Invocation, Vec<PathBuf>)> {
    ordinary_reusing(record, argv, read, None)
}

fn ordinary_reusing(
    record: &Record,
    argv: &[OsString],
    read: &mut dyn FnMut(&Path) -> io::Result<Vec<u8>>,
    reuse: Option<&Invocation>,
) -> io::Result<(Invocation, Vec<PathBuf>)> {
    if record.environment.iter().any(|(name, value)| !compiler_setting(name, value)) {
        return Err(invalid("unexpected environment key in compiler record"));
    }
    let mut inputs: BTreeMap<_, _> =
        reuse.into_iter().flat_map(|inv| &inv.inputs).map(|file| (file.path.as_os_str(), &file.bytes)).collect();
    let link = inventory_with(&record.cwd, argv, |path| {
        let bytes = read(path)?;
        Ok(match inputs.remove(path.as_os_str()) {
            Some(data) if data.as_ref() == bytes => data.clone(),
            _ => Arc::from(bytes),
        })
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
    Ok((link, Vec::new()))
}

impl Record {
    fn arguments(&self, driver: &Path) -> io::Result<Vec<OsString>> {
        if self
            .environment
            .iter()
            .any(|(name, value)| !compiler_setting(name, value) && !LLVM_ENV.contains(&name.as_str()))
        {
            return Err(invalid("unexpected environment key in compiler record"));
        }
        if [driver, &self.cwd].iter().any(|p| p.to_str().is_none_or(|s| s.contains('\0')))
            || self.argv.iter().chain(self.environment.values()).any(|v| v.contains('\0'))
        {
            return Err(invalid("expected UTF-8 process arguments and paths without NUL"));
        }
        if !driver.is_absolute() || !self.cwd.is_absolute() {
            return Err(invalid("expected absolute driver and working directory paths"));
        }
        Ok(std::iter::once(driver.as_os_str().to_owned()).chain(self.argv.iter().map(OsString::from)).collect())
    }

    /// The caller identifies the actual executable and its argv[0] spelling.
    /// Keep the working tree unchanged from this call through seal(). The
    /// recorder trusts the process to use these paths. Linux also monitors
    /// temporary redirects and writes on local filesystems. Mount changes,
    /// mmap writes and remote mutations can escape filesystem notifications.
    pub fn prepare(self, driver: &Path) -> io::Result<Prepared> {
        self.prepare_using(driver, ordinary, true)
    }

    /// As in prepare, using a driver-specific parser and auxiliary outputs.
    /// Custom discovery sees complete inputs: plugin sidecar names can
    /// depend on the exact members demanded from an ordinary archive.
    pub fn prepare_with(self, driver: &Path, discover: Discover) -> io::Result<Prepared> {
        self.prepare_using(driver, discover, false)
    }

    fn prepare_using(self, driver: &Path, discover: Discover, prefix_only: bool) -> io::Result<Prepared> {
        let argv = self.arguments(driver)?;
        #[cfg(target_os = "linux")]
        let mut watches = watch::Watches::new()?;
        #[cfg(target_os = "linux")]
        watches.track(driver)?;
        let (driver_sha256, generation) = read_generation(driver, |_| Ok(()))?;
        let mut generations = vec![(driver.to_owned(), generation)];
        let mut files = Vec::new();
        let (link, sidecars) = discover(&self, &argv, &mut |path| {
            #[cfg(target_os = "linux")]
            watches.track(path)?;
            observe(path, &mut files, &mut generations, prefix_only)
        })?;
        let mut unique = BTreeSet::new();
        for path in &sidecars {
            if path == &link.output
                || !unique.insert(path)
                || !path.symlink_metadata().is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
            {
                return Err(invalid(format!("expected a fresh auxiliary output: {}", path.display())));
            }
        }
        let manifest = Manifest {
            version: VERSION,
            record: self,
            driver: driver.into(),
            driver_sha256,
            files,
            unchecked: link.unchecked,
            output_sha256: String::new(),
        };
        Ok(Prepared {
            #[cfg(target_os = "linux")]
            watches,
            generations,
            manifest,
            output: link.output,
            sidecars,
        })
    }
}

// Only immutable snapshot blobs may share storage. Never link to the
// application or an original build input. Compare against the live stream
// once more after creating the link, including the final length.
fn share(prior: &Path, dir: &Path, name: &str, source: &Path, prelinked: bool) -> io::Result<bool> {
    let dest = dir.join(name);
    if !prelinked {
        match fs::hard_link(prior.join(name), &dest) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            result => result?,
        }
    }
    if !dest.symlink_metadata()?.is_file() {
        return Err(invalid("expected a regular shared blob"));
    }
    let mut existing = File::open(dest)?;
    let mut check = Vec::new();
    let actual = stream(source, |chunk| {
        check.resize(chunk.len(), 0);
        existing.read_exact(&mut check)?;
        if chunk != check {
            return Err(invalid("shared blob changed"));
        }
        Ok(())
    })?;
    if actual != name || existing.read(&mut [0])? != 0 {
        return Err(invalid("wrong shared blob digest or length"));
    }
    Ok(true)
}

enum Publication<'a> {
    Fresh,
    Shared(&'a Path),
    Prelinked(&'a Path),
}

impl Prepared {
    /// Accept a successful result, rechecking every earlier absence as well
    /// as the bytes actually copied. Publish the manifest last in a new dir.
    pub fn seal(self, dir: &Path) -> io::Result<String> {
        self.publish(dir, Publication::Fresh)
    }

    /// As in seal, recheck every lookup. Reuse equal blobs by hard link
    /// from a trusted immutable snapshot on the same filesystem.
    pub fn seal_shared(self, dir: &Path, prior: &Path) -> io::Result<String> {
        self.publish(dir, Publication::Shared(prior))
    }

    /// Like seal_shared, with a staged directory containing a subset of
    /// the expected immutable input blobs. Preparing these links before
    /// the entire history avoids changing input ctimes between stages.
    pub fn seal_prelinked(self, dir: &Path, prior: &Path) -> io::Result<String> {
        self.publish(dir, Publication::Prelinked(prior))
    }

    fn publish(mut self, dir: &Path, mode: Publication<'_>) -> io::Result<String> {
        let prior = match mode {
            Publication::Fresh => None,
            Publication::Shared(path) | Publication::Prelinked(path) => Some(path),
        };
        if prior.is_some_and(|p| !p.join("manifest.json").is_file()) {
            return Err(invalid("missing prior snapshot"));
        }
        let manifest = &mut self.manifest;
        if stream(&manifest.driver, |_| Ok(()))? != manifest.driver_sha256 {
            return Err(invalid("linker changed during capture"));
        }
        // The adapter derives these paths again on replay. The bytes use
        // the same content-addressed storage as all other observations.
        for path in self.sidecars {
            if !path.symlink_metadata()?.is_file() {
                return Err(invalid("expected a regular auxiliary output"));
            }
            let (hash, generation) = read_generation(&path, |_| Ok(()))?;
            self.generations.push((path.clone(), generation));
            manifest.files.push(Observation { path, sha256: Some(hash) });
        }
        let mut staged = BTreeSet::new();
        if matches!(mode, Publication::Prelinked(_)) {
            if !dir.symlink_metadata()?.is_dir() {
                return Err(invalid("expected a staged input directory"));
            }
            let expected: BTreeSet<_> = manifest.files.iter().filter_map(|row| row.sha256.as_ref()).collect();
            for entry in fs::read_dir(dir)? {
                let file = entry?;
                let key = file.file_name().into_string().map_err(|_| invalid("invalid blob name"))?;
                if !file.file_type()?.is_file() || !expected.contains(&key) {
                    return Err(invalid("unexpected staged entry"));
                }
                staged.insert(key);
            }
        } else {
            fs::create_dir(dir)?;
        }
        let mut written = BTreeSet::new();
        for row in &manifest.files {
            let Some(expected) = &row.sha256 else {
                if !row.path.metadata().is_err_and(|e| e.kind() == io::ErrorKind::NotFound) {
                    return Err(invalid(format!("search result changed: {}", row.path.display())));
                }
                continue;
            };
            // Recheck duplicates too. Only the first copy needs storage.
            let first = written.insert(expected);
            if first
                && let Some(base) = prior
                && share(base, dir, expected, &row.path, staged.contains(expected))?
            {
                continue;
            }
            let mut dest = first.then(|| File::create_new(dir.join(expected))).transpose()?;
            let actual = stream(&row.path, |data| dest.as_mut().map_or(Ok(()), |f| f.write_all(data)))?;
            if &actual != expected {
                return Err(invalid(format!("input changed: {}", row.path.display())));
            }
        }
        if let Some(base) = prior {
            // Derive the key before storing a potentially large output.
            // A no-op needs no extra image even during publication.
            let expected = stream(&self.output, |_| Ok(()))?;
            if !written.contains(&expected) && !share(base, dir, &expected, &self.output, false)? {
                let mut dest = File::create_new(dir.join(&expected))?;
                if stream(&self.output, |data| dest.write_all(data))? != expected {
                    return Err(invalid("output changed during capture"));
                }
            }
            manifest.output_sha256 = expected;
        } else {
            // Ordinary captures copy and hash the output in one pass.
            let pending = dir.join("output.tmp");
            let mut output = File::create_new(&pending)?;
            manifest.output_sha256 = stream(&self.output, |data| output.write_all(data))?;
            drop(output);
            if written.contains(&manifest.output_sha256) {
                fs::remove_file(pending)?;
            } else {
                fs::rename(pending, dir.join(&manifest.output_sha256))?;
            }
        }
        for (path, expected) in self.generations {
            if Generation::from(path.metadata()?) != expected {
                return Err(changed(&path));
            }
        }
        #[cfg(target_os = "linux")]
        self.watches.check()?;
        let bytes = serde_json::to_vec_pretty(manifest)?;
        File::create_new(dir.join("manifest.json"))?.write_all(&bytes)?;
        Ok(digest(&bytes))
    }
}

fn hash_name(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Read a regular file only if its bytes match an independently supplied pin.
pub fn verified_file(path: &Path, expected: &str) -> io::Result<Vec<u8>> {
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
    replay_reusing(dir, expected, None)
}

/// Read and authenticate the complete snapshot, including missing lookups.
/// Equal input bytes can share storage with an already replayed invocation.
/// Nothing in the other invocation can replace a missing or damaged blob.
pub fn replay_reusing(dir: &Path, expected: &str, reuse: Option<&Invocation>) -> io::Result<Replay> {
    replay_with(dir, expected, |r, argv, read| ordinary_reusing(r, argv, read, reuse)).map(|(saved, _)| saved)
}

/// Recompute the file list and auxiliary output paths from the pinned
/// arguments. Never open the paths recorded in the original environment.
pub fn replay_with(
    dir: &Path,
    expected: &str,
    discover: impl FnOnce(
        &Record,
        &[OsString],
        &mut dyn FnMut(&Path) -> io::Result<Vec<u8>>,
    ) -> io::Result<(Invocation, Vec<PathBuf>)>,
) -> io::Result<(Replay, Vec<Vec<u8>>)> {
    let bytes = verified_file(&dir.join("manifest.json"), expected)?;
    let manifest: Manifest = serde_json::from_slice(&bytes)?;
    if manifest.version != VERSION || !hash_name(&manifest.driver_sha256) {
        return Err(invalid("unsupported snapshot version or malformed driver digest"));
    }
    let argv = manifest.record.arguments(&manifest.driver)?;
    // Path equality folds redundant separators and "." but keeps "..",
    // which may traverse a symlink. Check consistency separately from
    // the exact spelling and order required for each lookup.
    let mut observations = BTreeMap::from([(manifest.driver.as_path(), Some(manifest.driver_sha256.as_str()))]);
    let mut files = manifest.files.iter();
    let mut read = |path: &Path| {
        let row = files
            .next()
            .filter(|row| row.path.as_os_str() == path.as_os_str())
            .ok_or_else(|| invalid(format!("unrecorded lookup: {}", path.display())))?;
        let digest = row.sha256.as_deref();
        if observations.insert(&row.path, digest).is_some_and(|old| old != digest) {
            return Err(invalid(format!("inconsistent observations of {}", path.display())));
        }
        match digest {
            Some(hash) => blob(dir, hash),
            None => Err(io::ErrorKind::NotFound.into()),
        }
    };
    let (invocation, sidecars) = discover(&manifest.record, &argv, &mut read)?;
    let outputs = sidecars.iter().map(|p| read(p)).collect::<io::Result<Vec<_>>>()?;
    if observations.get(invocation.output.as_path()).is_some_and(|&old| old != Some(manifest.output_sha256.as_str())) {
        return Err(invalid("inconsistent observations of output path"));
    }
    if files.next().is_some() || invocation.unchecked != manifest.unchecked {
        return Err(invalid("unexpected file observations or different output options"));
    }
    Ok((
        Replay {
            invocation,
            environment: manifest.record.environment,
            driver_sha256: manifest.driver_sha256,
            image: blob(dir, &manifest.output_sha256)?,
        },
        outputs,
    ))
}
