use crate::{Driver, Error, Error::Unsupported, Files, Input, options::Operand};
use std::io;
use std::path::{Path, PathBuf};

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

pub(crate) fn resolve(
    cwd: &Path,
    driver: Driver,
    sysroot: Option<&str>,
    directories: &[PathBuf],
    operand: Operand<'_>,
    files: &mut Files<impl FnMut(&Path) -> io::Result<Vec<u8>>>,
) -> Result<Input, Error> {
    let Operand { name, library, state, group } = operand;
    let mut missing = Vec::new();
    let (path, bytes) = if library {
        let names = candidates(name, state.static_only)?;
        // A .a in an earlier directory beats a .so in a later one.
        let mut found = None;
        'search: for directory in directories {
            for file in &names {
                let path = directory.join(file);
                if let Some(bytes) = files.lookup(&path)? {
                    found = Some((path, bytes));
                    break 'search;
                }
                missing.push(path);
            }
        }
        found.ok_or_else(|| Unsupported(format!("-l{name} not resolved by explicit search paths: {missing:?}")))?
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
