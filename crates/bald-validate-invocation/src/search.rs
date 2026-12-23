//! Find the file that an argument or a script names.
use crate::files::{Files, candidates};
use crate::options::Operand;
use crate::paths::Paths;
use crate::{Error, Error::Unsupported, Input};
use object::archive::THIN_MAGIC;
use object::read::archive::{ArchiveFile, ArchiveKind};
use std::path::{Path, PathBuf};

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
        files
            .search(roots, paths, &mut missing)?
            .ok_or_else(|| Unsupported(format!("{name} not resolved by explicit search paths: {missing:?}")))?
    } else {
        let logical = roots.expand(name, false);
        let path = roots.physical(&logical);
        let bytes = files.require(&path)?;
        (logical, path, bytes)
    };
    let mut thin = Vec::new();
    let members = thin_members(&bytes).map_err(|why| Unsupported(format!("{}: {why}", path.display())))?;
    for member in members {
        let member = std::str::from_utf8(member).map_err(|_| Unsupported("non-UTF-8 thin member".into()))?;
        let dir = logical.parent().ok_or_else(|| Unsupported("archive has no parent".into()))?;
        thin.push(files.require(&roots.physical(&dir.join(member)))?);
    }
    Ok((logical, Input { path, bytes, thin, state, group, missing }))
}

/// Read external member paths in archive order, relative to the archive
/// directory. Load each path exactly once before replaying selection.
fn thin_members(bytes: &[u8]) -> Result<Vec<&[u8]>, String> {
    if !bytes.starts_with(&THIN_MAGIC) || bytes == THIN_MAGIC {
        return Ok(Vec::new());
    }
    let archive = ArchiveFile::parse(bytes).map_err(|e| e.to_string())?;
    if !matches!(archive.kind(), ArchiveKind::Gnu | ArchiveKind::Gnu64) {
        return Err("expected a GNU thin archive".into());
    }
    let mut paths = Vec::new();
    for member in archive.members() {
        let member = member.map_err(|e| e.to_string())?;
        let simple_offset = member.header().is_some_and(|h| {
            let name = h.name.trim_ascii_end();
            name.len() > 1 && name[0] == b'/' && name[1..].iter().all(u8::is_ascii_digit)
        });
        if !member.is_thin() || !simple_offset || member.name().is_empty() || member.name().contains(&0) {
            return Err("malformed or nested thin member".into());
        }
        paths.push(member.name());
    }
    Ok(paths)
}
