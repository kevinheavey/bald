//! Derive paths for test-time replay of Linux ELF commands. Keep logical
//! names until the complete lookup is known (including script references
//! and thin members). A relative name in a rooted link still uses the cwd.
#![forbid(unsafe_code)]

pub mod files;
pub mod placement;
pub mod response;
pub mod script;
pub mod symbols;

use std::path::{Component, Path, PathBuf};

#[derive(Clone, Copy)]
pub struct Paths<'a> {
    pub cwd: &'a Path,
    pub chroot: Option<&'a str>,
    pub sysroot: Option<&'a str>,
    pub gnu: bool,
}

impl Paths<'_> {
    /// Response files are expanded before these options take effect. A
    /// dynamic interpreter is a runtime name, never an input to this method.
    pub fn physical(self, logical: &Path) -> PathBuf {
        self.cwd.join(self.rebased(logical))
    }

    fn rebased(self, logical: &Path) -> PathBuf {
        if let Some(root) = self.chroot.filter(|s| !s.is_empty())
            && logical.is_absolute()
        {
            // Reduce the absolute path before prefixing it. Even excess
            // ".." components in the logical name stop at its own root.
            let mut names = Vec::new();
            for part in logical.components() {
                match part {
                    Component::Normal(name) => names.push(name),
                    Component::ParentDir => {
                        names.pop();
                    }
                    Component::RootDir | Component::CurDir | Component::Prefix(_) => {}
                }
            }
            let mut path = PathBuf::from(root);
            path.extend(names);
            path
        } else {
            logical.to_path_buf()
        }
    }

    /// Preserve the entire runtime string for LLD. GNU suppresses a
    /// repeated path in an earlier colon-separated list. Support one
    /// initial list followed by ordinary single-path additions.
    pub fn runtime(self, entries: &[&str]) -> Result<Option<String>, String> {
        let Some((&first, rest)) = entries.split_first() else {
            return Ok(None);
        };
        if entries.iter().any(|e| e.is_empty() || self.gnu && e.split(':').any(str::is_empty)) {
            return Err("empty runtime search path".into());
        }
        if !self.gnu {
            return Ok(Some(entries.join(":")));
        }
        let mut seen: std::collections::BTreeSet<_> = first.split(':').collect();
        let mut result = first.to_owned();
        for &path in rest {
            if path.contains(':') {
                return Err("additional GNU search path containing a colon".into());
            }
            if seen.insert(path) {
                result.push(':');
                result.push_str(path);
            }
        }
        Ok(Some(result))
    }

    /// GNU substitutes the prefix literally. LLD only roots '=' search
    /// directories and inserts a separator even for a relative suffix.
    pub fn expand(self, word: &str, directory: bool) -> PathBuf {
        let root = self.sysroot.unwrap_or("");
        if self.gnu {
            for marker in ["=", "$SYSROOT", "${SYSROOT}"] {
                if let Some(tail) = word.strip_prefix(marker) {
                    let root = if root == "/" { "" } else { root };
                    return PathBuf::from(format!("{root}{tail}"));
                }
            }
        } else if directory && let Some(tail) = word.strip_prefix('=') {
            return if root.is_empty() {
                PathBuf::from(tail)
            } else {
                Path::new(root).join(tail.trim_start_matches('/'))
            };
        }
        PathBuf::from(word)
    }

    /// A script in a sysroot interprets absolute names inside it. This is
    /// independent of --chroot. An explicit =/ works from any script.
    pub fn script_paths(self, directories: &[PathBuf], script: &Path, name: &str) -> Result<Vec<PathBuf>, String> {
        let explicit = name.starts_with("=/") || self.gnu && name.starts_with("$SYSROOT/");
        if explicit || name.starts_with('/') {
            let path = &name[name.find('/').unwrap()..];
            if let Some(root) = self.sysroot.filter(|r| !r.is_empty()) {
                let root = Path::new(root);
                if [script, root, Path::new(path)].iter().any(|p| p.components().any(|c| c == Component::ParentDir)) {
                    return Err("ambiguous script sysroot traversal".into());
                }
                let rooted = root.join(path.trim_start_matches('/'));
                if explicit {
                    return Ok(vec![rooted]);
                }
                // LLD tests named ancestors. A relative name "lib/x.so"
                // has no "." ancestor, unlike "./lib/x.so". With a relative
                // sysroot and chroot, keep differing namespaces unsupported.
                let inside = if self.gnu {
                    self.physical(script).starts_with(self.physical(root))
                } else {
                    self.rebased(script)
                        .ancestors()
                        .filter(|p| !p.as_os_str().is_empty())
                        .any(|p| self.cwd.join(p) == self.physical(root))
                };
                if inside {
                    if root.is_relative()
                        && self.chroot.is_some_and(|s| !s.is_empty())
                        && self.physical(&rooted) != self.physical(Path::new(path))
                    {
                        return Err("ambiguous relative script sysroot with --chroot".into());
                    }
                    return Ok(vec![rooted]);
                }
            }
            return Ok(vec![PathBuf::from(path)]);
        }
        if name.contains(['$', '=']) {
            return Err(format!("script path marker in {name:?}"));
        }
        let parent = script.parent().ok_or("input script has no parent")?;
        let mut paths = vec![parent.join(name)];
        if self.physical(parent) != self.cwd {
            paths.push(PathBuf::from(name));
        }
        paths.extend(directories.iter().map(|dir| dir.join(name)));
        Ok(paths)
    }
}
