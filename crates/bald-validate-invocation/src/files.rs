//! Preserve positive and negative observations across all input lookups.
use std::{
    collections::BTreeMap,
    ffi::OsString,
    io,
    path::{Path, PathBuf},
    sync::Arc,
};

/// Logical name, resolved host path and observed contents.
type Located = (PathBuf, PathBuf, Arc<[u8]>);

pub(crate) struct Files<'a> {
    read: &'a mut dyn FnMut(&Path) -> io::Result<Arc<[u8]>>,
    // Preserve the exact spelling, including trailing slashes.
    cache: BTreeMap<OsString, Option<Arc<[u8]>>>,
}

impl<'a> Files<'a> {
    pub fn new(read: &'a mut dyn FnMut(&Path) -> io::Result<Arc<[u8]>>) -> Self {
        Self { read, cache: BTreeMap::new() }
    }

    pub fn lookup(&mut self, path: &Path) -> Result<Option<Arc<[u8]>>, io::Error> {
        if let Some(value) = self.cache.get(path.as_os_str()) {
            return Ok(value.clone());
        }
        let bytes = match (self.read)(path) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(io::Error::other(format!("{}: {e}", path.display()))),
        };
        self.cache.insert(path.into(), bytes.clone());
        Ok(bytes)
    }

    /// Retain the misses that establish why a script or library was selected.
    pub fn search(
        &mut self,
        roots: crate::paths::Paths<'_>,
        candidates: Vec<PathBuf>,
        missing: &mut Vec<PathBuf>,
    ) -> io::Result<Option<Located>> {
        for logical in candidates {
            let path = roots.physical(&logical);
            if let Some(bytes) = self.lookup(&path)? {
                return Ok(Some((logical, path, bytes)));
            }
            missing.push(path);
        }
        Ok(None)
    }

    pub fn require(&mut self, path: &Path) -> Result<Arc<[u8]>, io::Error> {
        self.lookup(path)?.ok_or_else(|| io::Error::other(format!("missing input {}", path.display())))
    }
}

pub(crate) fn candidates(name: &str, static_only: bool) -> Result<Vec<String>, String> {
    if name.contains('/') || matches!(name, "" | ":") {
        return Err(format!("expected a library basename after -l, got {name:?}"));
    }
    if let Some(exact) = name.strip_prefix(':') {
        return Ok(vec![exact.to_owned()]);
    }
    let mut names = Vec::new();
    if !static_only {
        names.push(format!("lib{name}.so"));
    }
    names.push(format!("lib{name}.a"));
    Ok(names)
}
