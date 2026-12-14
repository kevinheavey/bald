use crate::{Error, Error::Unsupported, Files, Input, options::Operand};
use bald_validate_paths::Paths;
use std::path::{Path, PathBuf};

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
    roots: Paths<'_>,
    directories: &[PathBuf],
    operand: Operand<'_>,
    script: Option<&Path>,
    included: bool,
    files: &mut Files<'_>,
) -> Result<(PathBuf, Input), Error> {
    let Operand { name, library, state, group } = operand;
    let mut missing = Vec::new();
    let (logical, path, bytes) = if library || script.is_some() {
        let paths = if included {
            std::iter::once(PathBuf::from(name)).chain(directories.iter().map(|dir| dir.join(name))).collect()
        } else if !library && let Some(origin) = script {
            roots.script_paths(directories, origin, name).map_err(Unsupported)?
        } else {
            // A .a in an earlier directory beats a .so in a later one.
            let names = candidates(name, state.static_only)?;
            directories.iter().flat_map(|dir| names.iter().map(|n| dir.join(n))).collect()
        };
        let mut found = None;
        for logical in paths {
            let path = roots.physical(&logical);
            if let Some(bytes) = files.lookup(&path)? {
                found = Some((logical, path, bytes));
                break;
            }
            missing.push(path);
        }
        found.ok_or_else(|| Unsupported(format!("{name} not resolved by explicit search paths: {missing:?}")))?
    } else {
        let logical = roots.expand(name, false);
        let path = roots.physical(&logical);
        let bytes = files.require(&path)?;
        (logical, path, bytes)
    };
    let mut thin = Vec::new();
    let members = bald_validate_archive::thin_members(&bytes)
        .map_err(|why| Unsupported(format!("{}: {why:?}", path.display())))?;
    for member in members {
        let member = std::str::from_utf8(member).map_err(|_| Unsupported("non-UTF-8 thin member".into()))?;
        let dir = logical.parent().ok_or_else(|| Unsupported("archive has no parent".into()))?;
        thin.push(files.require(&roots.physical(&dir.join(member)))?);
    }
    Ok((logical, Input { path, bytes, thin, state, group, missing }))
}
