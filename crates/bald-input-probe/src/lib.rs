//! Filesystem probes that retain negative lookups in the input cache.
#![forbid(unsafe_code)]

use bald_input_cache_state::{CacheRecorder, note_miss};
use std::path::Path;

pub fn exists(cache: CacheRecorder<'_>, path: &Path) -> bool {
    let found = entry_exists(path);
    if !found {
        note_miss(cache, path);
    }
    found
}

/// `path.exists()`, which on Windows opens the file: read its directory
/// entry instead, unless it is a link or directory.
fn entry_exists(path: &Path) -> bool {
    #[cfg(windows)]
    match bald_input_name::windows_entry(path) {
        Ok(entry) if entry.is_plain_file() => return true,
        Err(error) if file_not_found(&error) => return false,
        _ => {}
    }
    path.exists()
}

pub fn is_file(cache: CacheRecorder<'_>, path: &Path) -> bool {
    let found = plain_is_file(path);
    if !found {
        note_miss(cache, path);
    }
    found
}

/// `path.is_file()`, which on Windows opens, queries and closes the file,
/// each step taking the NTFS volume lock: read its directory entry instead,
/// unless it is a link. Parallel probes of Chromium's 24,000 inputs spent
/// four CPU-seconds contending for that lock.
pub fn plain_is_file(path: &Path) -> bool {
    #[cfg(windows)]
    match bald_input_name::windows_entry(path) {
        Ok(entry) if entry.is_plain_file() => return true,
        Ok(entry) if entry.is_plain_directory() => return false,
        Err(error) if file_not_found(&error) => return false,
        _ => {}
    }
    path.is_file()
}

/// Only `ERROR_FILE_NOT_FOUND` settles a probe. A path longer than
/// `MAX_PATH` reads as `ERROR_PATH_NOT_FOUND` even when the file exists (Bald
/// is not long-path aware, and the standard library adds the `\\?\` prefix
/// the plain call lacks), so that and other failures defer to the slow probe.
#[cfg(windows)]
fn file_not_found(error: &std::io::Error) -> bool {
    const ERROR_FILE_NOT_FOUND: i32 = 2;
    error.raw_os_error() == Some(ERROR_FILE_NOT_FOUND)
}

/// Record both present candidates and failed probes during tool discovery.
/// Rejected tools are dependencies too: replacing one may make it compatible.
pub fn record_file_probe(
    par: &bald_par::Par,
    context: &bald_input_load::InputContext<'_>,
    path: &Path,
) -> anyhow::Result<()> {
    // A full link may change only its compiler, leaving parsed-object records
    // unchanged. Refresh the ledger rather than retaining the old tool proof.
    bald_input_cache_state::mark_cache_stale(context.cache_recorder());
    if plain_is_file(path) {
        bald_input_load::mmap_input(par, context, path)?;
    } else {
        bald_input_cache_state::note_miss(context.cache_recorder(), path);
    }
    Ok(())
}

/// A path with its hash. Hashing one goes through its components, which takes
/// longer than all else about a set of tens of thousands: workers make these.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HashedPath<'p>(u64, &'p Path);

impl<'p> HashedPath<'p> {
    pub fn new(path: &'p Path) -> Self {
        use std::hash::BuildHasher as _;
        Self(rustc_hash::FxBuildHasher.hash_one(path), path)
    }
}

impl std::hash::Hash for HashedPath<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.0);
    }
}

/// Paths compared as their [`std::fs::canonicalize`] forms compare, which
/// opens each file on Windows (tens of microseconds apiece). Two paths can
/// share a canonical form only when their final names agree up to case, or
/// one of them is an unusual spelling (non-ASCII, an 8.3 `~` name, trailing
/// dots or spaces) or a link; any other pair differs without canonicalizing.
#[derive(Default)]
pub struct CanonicalSet {
    paths: Vec<std::path::PathBuf>,
    names: std::collections::HashSet<Vec<u8>>,
    indexed: usize,
    unusual: bool,
    keys: Option<std::collections::HashSet<std::path::PathBuf>>,
}

impl CanonicalSet {
    pub fn insert(&mut self, path: &Path) {
        if let Some(keys) = &mut self.keys {
            keys.insert(canonical(path));
        }
        self.paths.push(path.to_path_buf());
    }

    /// Look at the paths inserted, in parallel, as the first `contains` would
    /// one by one: each takes a system call, and a link can have thousands.
    pub fn index(&mut self, par: &bald_par::Par) {
        use rayon::iter::ParallelIterator as _;
        if !self.unusual && self.keys.is_none() {
            let names: Vec<Option<Vec<u8>>> =
                par.iter(&self.paths[self.indexed..]).map(|path| plain_name(path)).collect();
            self.unusual = names.contains(&None);
            self.names.extend(names.into_iter().flatten());
            self.indexed = self.paths.len();
        }
    }

    pub fn contains(&mut self, path: &Path) -> bool {
        if !self.unusual {
            // Most explicit-only links never need to compare library paths.
            // Defer their filesystem probes until an actual lookup.
            self.unusual = self.paths[self.indexed..].iter().any(|input| match plain_name(input) {
                Some(name) => {
                    self.names.insert(name);
                    false
                }
                None => true,
            });
            self.indexed = self.paths.len();
            if !self.unusual && plain_name(path).is_some_and(|name| !self.names.contains(&name)) {
                return false;
            }
        }
        let paths = &self.paths;
        let keys = self.keys.get_or_insert_with(|| paths.iter().map(|path| canonical(path)).collect());
        keys.contains(&canonical(path))
    }
}

fn canonical(path: &Path) -> std::path::PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// `path`'s lowercased final name, unless it is an unusual spelling or a link.
fn plain_name(path: &Path) -> Option<Vec<u8>> {
    let name = path.file_name()?.as_encoded_bytes();
    let unusual = !name.is_ascii() || name.contains(&b'~') || name.ends_with(b".") || name.ends_with(b" ");
    (!unusual && !is_link(path)).then(|| name.to_ascii_lowercase())
}

fn is_link(path: &Path) -> bool {
    #[cfg(windows)]
    return bald_input_name::windows_entry(path).is_ok_and(|entry| !entry.is_plain_file());
    #[cfg(not(windows))]
    return std::fs::symlink_metadata(path).is_ok_and(|metadata| metadata.file_type().is_symlink());
}

#[cfg(test)]
mod tests {
    use super::CanonicalSet;

    #[test]
    fn canonical_set_matches_the_same_file_under_another_spelling() {
        let dir = tempfile::tempdir().unwrap();
        for name in ["a", "b"] {
            std::fs::create_dir(dir.path().join(name)).unwrap();
            std::fs::write(dir.path().join(name).join("x.lib"), name).unwrap();
        }
        std::fs::write(dir.path().join("a").join("y.lib"), "y").unwrap();
        let mut set = CanonicalSet::default();
        set.insert(&dir.path().join("a").join("x.lib"));
        assert!(set.contains(&dir.path().join("a").join(".").join("x.lib")));
        assert!(set.contains(&dir.path().join("b").join("..").join("a").join("x.lib")));
        assert!(!set.contains(&dir.path().join("b").join("x.lib")));
        assert!(!set.contains(&dir.path().join("a").join("y.lib")));
        if cfg!(windows) {
            assert!(set.contains(&dir.path().join("a").join("X.LIB")));
        }
        // Inserted after the set has canonicalized its paths.
        set.insert(&dir.path().join("a").join("y.lib"));
        assert!(set.contains(&dir.path().join("a").join("y.lib")));
        assert!(set.contains(&dir.path().join("a").join("Y.lib")) || !cfg!(windows));
    }

    #[cfg(unix)]
    #[test]
    fn canonical_set_checks_new_aliases_after_a_lookup() {
        let dir = tempfile::tempdir().unwrap();
        let original = dir.path().join("original.lib");
        let target = dir.path().join("target.lib");
        let alias = dir.path().join("alias.lib");
        std::fs::write(&original, "").unwrap();
        std::fs::write(&target, "").unwrap();
        std::os::unix::fs::symlink(&target, &alias).unwrap();

        let mut set = CanonicalSet::default();
        set.insert(&original);
        assert!(!set.contains(&target));
        set.insert(&alias);
        assert!(set.contains(&target));
    }

    #[test]
    fn entry_probes_agree_with_the_standard_library() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("x.obj");
        std::fs::write(&file, "x").unwrap();
        // Past `MAX_PATH`, where the plain Windows call cannot see the file.
        let deep = (0..30).fold(dir.path().to_path_buf(), |path, depth| path.join(format!("dir{depth:02}xxxxxxxxx")));
        std::fs::create_dir_all(&deep).unwrap();
        std::fs::write(deep.join("x.obj"), "x").unwrap();
        let mut paths = vec![
            file.clone(),
            dir.path().to_path_buf(),
            dir.path().join("missing.obj"),
            deep.join("x.obj"),
            deep.join("missing.obj"),
            dir.path().join("missing").join("x.obj"),
        ];
        // Links follow their targets; creating one may need a privilege.
        #[cfg(windows)]
        let linked = std::os::windows::fs::symlink_file(&file, dir.path().join("link.obj"));
        #[cfg(unix)]
        let linked = std::os::unix::fs::symlink(&file, dir.path().join("link.obj"));
        if linked.is_ok() {
            paths.push(dir.path().join("link.obj"));
        }
        for path in paths {
            assert_eq!(super::plain_is_file(&path), path.is_file(), "{}", path.display());
            assert_eq!(super::entry_exists(&path), path.exists(), "{}", path.display());
        }
    }
}
