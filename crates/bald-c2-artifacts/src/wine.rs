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
        let path = self.map(path)?;
        if path.exists() {
            return Some(path);
        }
        spelling(&path).ok()
    }

    fn map(&self, path: &Path) -> Option<PathBuf> {
        if path.is_absolute() {
            return Some(path.to_owned());
        }
        let name = path.to_str()?;
        let name = name.strip_prefix(r"\\?\").unwrap_or(name);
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

// Windows uses simple case mappings. Do not match multi-character
// expansions (e.g. sharp-s against "ss") or choose between aliases.
fn fold(name: &str) -> impl Iterator<Item = char> + '_ {
    name.chars().map(|ch| {
        let mut upper = ch.to_uppercase();
        let first = upper.next().unwrap_or(ch);
        if upper.next().is_some() { ch } else { first }
    })
}

fn spelling(path: &Path) -> Result<PathBuf> {
    let mut out = PathBuf::new();
    for part in path.components() {
        let candidate = out.join(part);
        if candidate.try_exists()? || !out.is_dir() {
            out = candidate;
            continue;
        }
        let name = part.as_os_str().to_str().context("invalid Wine path")?;
        let mut found = None;
        for entry in fs::read_dir(&out)? {
            let item = entry?.file_name();
            if item.to_str().is_some_and(|s| fold(s).eq(fold(name))) {
                ensure!(found.is_none(), "ambiguous Wine spelling for {}", path.display());
                found = Some(item);
            }
        }
        out.push(found.as_deref().unwrap_or(part.as_os_str()));
    }
    Ok(out)
}

/// Match the exact host spelling, including parent directories. Retain
/// the reported drive even when several drives share the same root.
#[cfg(unix)]
pub fn normalize_wine_search(log: &mut Vec<u8>) -> Result<()> {
    let drives = Drives::current();
    let mut seen = std::collections::HashMap::<Vec<u8>, Vec<u8>>::new();
    let mut result = Vec::new();
    let (mut at, mut copied) = (0, 0);
    for line in log.split_inclusive(|&b| b == b'\n') {
        let start = at;
        at += line.len();
        let Some(raw) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        let drive = raw.strip_prefix(br"\\?\").unwrap_or(raw);
        if !matches!(drive, [_, b':', b'\\' | b'/', ..])
            || !raw.last_chunk::<4>().is_some_and(|ext| ext.eq_ignore_ascii_case(b".lib"))
        {
            continue;
        }
        let replacement = if let Some(name) = seen.get(raw) {
            name
        } else {
            let path = drives.map(Path::new(std::str::from_utf8(raw)?)).context("unmapped Wine library drive")?;
            let replacement = if path.try_exists()? && drive.len() == raw.len() {
                Vec::new()
            } else {
                let host = spelling(&path)?;
                ensure!(host.is_file(), "cannot resolve Wine library {}", host.display());
                let root = drives.root(drive[0].to_ascii_lowercase()).context("unmapped Wine drive")?;
                let name = host.strip_prefix(root)?.to_str().context("invalid Wine path")?;
                format!("{}:\\{}", char::from(drive[0]), name.replace('/', "\\")).into_bytes()
            };
            seen.entry(raw.to_vec()).or_insert(replacement)
        };
        if !replacement.is_empty() {
            let end = start + line.trim_ascii_end().len() - 1;
            result.extend_from_slice(&log[copied..end - raw.len()]);
            result.extend_from_slice(replacement);
            copied = end;
        }
    }
    if copied != 0 {
        result.extend_from_slice(&log[copied..]);
        *log = result;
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
        fs::create_dir(root.join("Ünicode")).unwrap();
        let lib = root.join("Ünicode/λ.LIB");
        fs::write(&lib, []).unwrap();
        assert_eq!(drives.host(Path::new(r"\\?\R:\ünicode\Λ.lib")).unwrap(), lib);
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
