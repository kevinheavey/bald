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
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return false,
        _ => {}
    }
    path.exists()
}

pub fn is_file(cache: CacheRecorder<'_>, path: &Path) -> bool {
    let found = path.is_file();
    if !found {
        note_miss(cache, path);
    }
    found
}

/// Record both present candidates and failed probes during tool discovery.
/// Rejected tools are dependencies too: replacing one may make it compatible.
pub fn record_file_probe(context: &bald_input_load::InputContext<'_>, path: &Path) -> anyhow::Result<()> {
    // A full link may change only its compiler, leaving parsed-object records
    // unchanged. Refresh the ledger rather than retaining the old tool proof.
    bald_input_cache_state::mark_cache_stale(context.cache_recorder());
    if path.is_file() {
        bald_input_load::mmap_input(context, path)?;
    } else {
        bald_input_cache_state::note_miss(context.cache_recorder(), path);
    }
    Ok(())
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
    unusual: bool,
    keys: Option<std::collections::HashSet<std::path::PathBuf>>,
}

impl CanonicalSet {
    pub fn insert(&mut self, path: &Path) {
        if let Some(keys) = &mut self.keys {
            keys.insert(canonical(path));
        }
        match plain_name(path) {
            Some(name) => self.names.insert(name),
            None => std::mem::replace(&mut self.unusual, true),
        };
        self.paths.push(path.to_path_buf());
    }

    pub fn contains(&mut self, path: &Path) -> bool {
        if !self.unusual && plain_name(path).is_some_and(|name| !self.names.contains(&name)) {
            return false;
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
        assert!(set.contains(&dir.path().join("a").join("Y.lib")) || !cfg!(windows));
    }
}
