use crate::{Driver, Error, Error::Unsupported, Files, Input, options::Operand};
use std::io;
use std::path::{Component, Path, PathBuf};

/// GNU substitutes the prefix literally. LLD only roots '=' search
/// directories and inserts a separator even for a relative suffix.
pub(crate) fn expand(cwd: &Path, driver: Driver, root: Option<&str>, word: &str, directory: bool) -> PathBuf {
    let root = root.unwrap_or("");
    if driver == Driver::Gnu {
        for marker in ["=", "$SYSROOT", "${SYSROOT}"] {
            if let Some(tail) = word.strip_prefix(marker) {
                let root = if root == "/" { "" } else { root };
                return cwd.join(format!("{root}{tail}"));
            }
        }
    } else if directory && let Some(tail) = word.strip_prefix('=') {
        return if root.is_empty() { cwd.join(tail) } else { cwd.join(root).join(tail.trim_start_matches('/')) };
    }
    cwd.join(word)
}

fn candidates(name: &str, static_only: bool) -> Result<Vec<String>, Error> {
    if name.contains('/') || matches!(name, "" | ":") {
        return Err(Unsupported(format!("expected a library basename after -l, got {name:?}")));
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

// A script written inside a sysroot interprets its absolute file
// references there too. An explicit =/ path works from any script.
// Relative names search beside the script before cwd and explicit -L.
fn script_paths(
    cwd: &Path,
    driver: Driver,
    root: Option<&str>,
    directories: &[PathBuf],
    script: &Path,
    name: &str,
) -> Result<Vec<PathBuf>, Error> {
    let explicit = name.starts_with("=/") || driver == Driver::Gnu && name.starts_with("$SYSROOT/");
    if explicit || name.starts_with('/') {
        let path = &name[name.find('/').unwrap()..];
        if let Some(root) = root.filter(|r| !r.is_empty()) {
            let root = cwd.join(root);
            if [script, &root, Path::new(path)].iter().any(|p| p.components().any(|c| c == Component::ParentDir)) {
                return Err(Unsupported("ambiguous script sysroot traversal".into()));
            }
            if explicit || script.starts_with(&root) {
                return Ok(vec![root.join(path.trim_start_matches('/'))]);
            }
        }
        return Ok(vec![PathBuf::from(path)]);
    }
    if name.contains(['$', '=']) {
        return Err(Unsupported(format!("script path marker in {name:?}")));
    }
    let parent = script.parent().ok_or_else(|| Unsupported("input script has no parent".into()))?;
    let mut paths = vec![parent.join(name)];
    if parent != cwd {
        paths.push(cwd.join(name));
    }
    paths.extend(directories.iter().map(|dir| dir.join(name)));
    Ok(paths)
}

pub(crate) fn resolve(
    cwd: &Path,
    driver: Driver,
    sysroot: Option<&str>,
    directories: &[PathBuf],
    operand: Operand<'_>,
    script: Option<&Path>,
    files: &mut Files<impl FnMut(&Path) -> io::Result<Vec<u8>>>,
) -> Result<Input, Error> {
    let Operand { name, library, state, group } = operand;
    let mut missing = Vec::new();
    let (path, bytes) = if library || script.is_some() {
        let paths = if !library && let Some(origin) = script {
            script_paths(cwd, driver, sysroot, directories, origin, name)?
        } else {
            // A .a in an earlier directory beats a .so in a later one.
            let names = candidates(name, state.static_only)?;
            directories.iter().flat_map(|dir| names.iter().map(|n| dir.join(n))).collect()
        };
        let mut found = None;
        for path in paths {
            if let Some(bytes) = files.lookup(&path)? {
                found = Some((path, bytes));
                break;
            }
            missing.push(path);
        }
        found.ok_or_else(|| Unsupported(format!("{name} not resolved by explicit search paths: {missing:?}")))?
    } else {
        let path = expand(cwd, driver, sysroot, name, false);
        let bytes = files.require(&path)?;
        (path, bytes)
    };
    let mut thin = Vec::new();
    let members = bald_validate_archive::thin_members(&bytes)
        .map_err(|why| Unsupported(format!("{}: {why:?}", path.display())))?;
    for member in members {
        let member = std::str::from_utf8(member).map_err(|_| Unsupported("non-UTF-8 thin member".into()))?;
        let dir = path.parent().ok_or_else(|| Unsupported("archive has no parent".into()))?;
        thin.push(files.require(&dir.join(member))?);
    }
    Ok(Input { path, bytes, thin, state, group, missing })
}
