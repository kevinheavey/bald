//! Translate paths at the host/Windows boundary. Wine maps each DOS
//! drive through a symlink in the active prefix, including Z itself.
use anyhow::{Context, Result, ensure};
use std::fs;
use std::path::{Path, PathBuf};

pub struct Drives {
    devices: Option<PathBuf>,
}

impl Drives {
    pub fn current() -> Self {
        use bald_env::{Var, get};
        Self::new(
            get(Var::WinePrefix)
                .map(PathBuf::from)
                .or_else(|| get(Var::Home).map(|p| PathBuf::from(p).join(".wine")))
                .as_deref(),
        )
    }

    pub fn new(prefix: Option<&Path>) -> Self {
        Self { devices: prefix.map(|p| p.join("dosdevices")) }
    }

    fn root(&self, letter: u8) -> Option<PathBuf> {
        let default = || (letter == b'z').then(|| PathBuf::from("/"));
        let Some(devices) = &self.devices else { return default() };
        let entry = devices.join(format!("{}:", char::from(letter)));
        // A fresh prefix has no dosdevices until Wine is first started.
        if !devices.try_exists().ok()? {
            return default();
        }
        let root = entry.canonicalize().ok()?;
        root.is_dir().then_some(root)
    }

    pub fn host(&self, path: &Path) -> Option<PathBuf> {
        if path.is_absolute() {
            return Some(path.to_owned());
        }
        let name = path.to_str()?;
        let [letter, b':', b'/' | b'\\', ..] = *name.as_bytes() else { return None };
        if !letter.is_ascii_alphabetic() {
            return None;
        }
        let mut result = self.root(letter.to_ascii_lowercase())?;
        for component in name[3..].split(['/', '\\']) {
            if component == ".." || component.contains(':') {
                return None;
            }
            if !matches!(component, "" | ".") {
                result.push(component);
            }
        }
        Some(result)
    }

    pub fn windows(&self, path: &Path) -> Option<PathBuf> {
        if !path.is_absolute() || path.components().any(|p| p == std::path::Component::ParentDir) {
            return None;
        }
        // Prefer the standard spelling when possible, so PGD identity
        // doesn't change just because Wine gained another drive mapping.
        for letter in (b'a'..=b'z').rev() {
            let Some(root) = self.root(letter) else { continue };
            if let Ok(rest) = path.strip_prefix(&root) {
                let name = rest.to_str()?;
                if name.contains(['\\', ':']) {
                    return None;
                }
                return Some(
                    format!("{}:\\{}", char::from(letter.to_ascii_uppercase()), name.replace('/', "\\")).into(),
                );
            }
        }
        None
    }
}

/// Wine's verbose LINK output can use the spelling in a /DEFAULTLIB
/// directive even when the host filename has different case. Replay
/// that exact host spelling, then verify its search order as usual.
/// Resolve the reported drive in the current Wine prefix.
#[cfg(unix)]
pub fn normalize_wine_search(log: &mut [u8]) -> Result<()> {
    let drives = Drives::current();
    let mut seen = std::collections::HashMap::<Vec<u8>, std::ffi::OsString>::new();
    for line in log.split_mut(|&b| b == b'\n') {
        let Some(raw) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        if !matches!(raw, [_, b':', b'\\' | b'/', ..])
            || !raw.last_chunk::<4>().is_some_and(|ext| ext.eq_ignore_ascii_case(b".lib"))
        {
            continue;
        }
        let end = line.trim_ascii_end().len() - 1;
        if let Some(spelling) = seen.get(raw) {
            if !spelling.is_empty() {
                line[end - spelling.len()..end].copy_from_slice(spelling.as_encoded_bytes());
            }
            continue;
        }
        let path = drives.host(Path::new(std::str::from_utf8(raw)?)).context("unmapped Wine library drive")?;
        if path.try_exists()? {
            seen.insert(raw.to_vec(), Default::default());
            continue;
        }
        let dir = path.parent().context("missing Wine library directory")?;
        let name = path.file_name().context("missing Wine library name")?;
        let mut spelling = None;
        for entry in fs::read_dir(dir).with_context(|| format!("reading library directory {}", dir.display()))? {
            let candidate = entry?.file_name();
            if candidate.eq_ignore_ascii_case(name) {
                ensure!(spelling.is_none(), "ambiguous Wine library spelling for {}", path.display());
                spelling = Some(candidate);
            }
        }
        let spelling = spelling.with_context(|| format!("cannot resolve Wine library {}", path.display()))?;
        seen.insert(raw.to_vec(), spelling.clone());
        line[end - name.len()..end].copy_from_slice(spelling.as_encoded_bytes());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn mapped_drive_round_trip_and_ambiguous_paths() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let devices = root.join("dosdevices");
        let drives = Drives::new(Some(&root));
        assert_eq!(drives.host(Path::new(r"Z:\dir")).unwrap(), Path::new("/dir"));
        std::fs::create_dir(&devices).unwrap();
        symlink("..", devices.join("r:")).unwrap();
        symlink("../dosdevices", devices.join("z:")).unwrap();
        let file = root.join("λ and space.pgd");
        let path = drives.windows(&file).unwrap();
        assert_eq!(path, Path::new(r"R:\λ and space.pgd"));
        assert_eq!(drives.host(&path).unwrap(), file);
        assert_eq!(drives.host(Path::new("z:/file")).unwrap(), devices.join("file"));
        for bad in [r"C:\unmapped", r"R:\..\x", r"R:foo", r"R:\d:\foo", r"\\share\a"] {
            assert!(drives.host(Path::new(bad)).is_none());
        }
        assert!(drives.windows(Path::new("/unmapped")).is_none());
    }
}
