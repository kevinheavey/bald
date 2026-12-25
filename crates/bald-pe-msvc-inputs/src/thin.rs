//! Keep the external paths from a thin archive separate from C2's numeric
//! input names. Only the driver opens them, through its normal input loader.
use crate::archive::rebuild;
use anyhow::{Context, Result, ensure};
use bald_coff_archive::{Archive, Member, is_msvc_gl, is_short_import};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};

#[inline]
pub fn is_thin(data: &[u8]) -> bool {
    data.starts_with(bald_ar::THIN_MAGIC)
}

#[derive(Default)]
pub struct Catalog<'a> {
    paths: FxHashMap<(usize, usize), &'a Path>,
    selected: FxHashMap<(usize, usize), &'a [u8]>,
}

pub type External<'a> = (PathBuf, &'a [u8]);

fn read<'a>(archive: &Path, name: &Path, mut load: impl FnMut(&Path) -> Result<&'a [u8]>) -> Result<External<'a>> {
    let path = archive.parent().unwrap_or_else(|| Path::new(".")).join(name);
    let bytes = load(&path)
        .with_context(|| format!("cannot read thin archive member {} from {}", path.display(), archive.display()))?;
    Ok((path, bytes))
}

pub fn unindexed_ir(path: &Path, data: &[u8], mut is_ir: impl FnMut(&Path) -> bool) -> Result<bool> {
    let archive = Archive::parse_offsets(data)?;
    let indexed: FxHashSet<_> = archive.index.iter().map(|&(_, offset)| offset).collect();
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    Ok(archive.members.iter().any(|(offset, member)| {
        !indexed.contains(offset) && matches!(member, Member::Thin(name) if is_ir(&dir.join(name)))
    }))
}

impl<'a> Catalog<'a> {
    /// The linker index names the members whose providers are already
    /// known. llvm-ar omits MSVC IR from this index. Discover just those
    /// extra /GL inputs and send them through the lazy object indexer.
    pub fn register(
        &mut self,
        slot: usize,
        path: &Path,
        data: &'a [u8],
        mut load: impl FnMut(&Path) -> Result<&'a [u8]>,
    ) -> Result<Vec<External<'a>>> {
        let archive = Archive::parse_serial(data)?;
        let indexed: FxHashSet<_> = archive.index.iter().map(|&(_, offset)| offset).collect();
        let mut extra = Vec::new();
        for (offset, member) in archive.members {
            let Member::Thin(name) = member else { continue };
            if indexed.contains(&offset) {
                self.paths.insert((slot, usize::try_from(offset)?), name);
            } else if let Ok(input) = read(path, name, &mut load)
                && is_msvc_gl(input.1)
            {
                extra.push(input);
            }
        }
        Ok(extra)
    }

    pub fn select(
        &mut self,
        key: (usize, usize),
        archive: &Path,
        load: impl FnMut(&Path) -> Result<&'a [u8]>,
    ) -> Result<External<'a>> {
        let name = self.paths.remove(&key).context("invalid or duplicate C2 thin member selection")?;
        let (path, bytes) = read(archive, name, load)?;
        ensure!(
            is_msvc_gl(bytes) || bald_coff::is_coff(bytes) || is_short_import(bytes),
            "expected a COFF or /GL input in {}",
            path.display()
        );
        self.selected.insert(key, bytes);
        Ok((path, bytes))
    }

    /// A weak override can require a native member even if the final
    /// archive walk would accept an alternate. IR was already compiled.
    pub fn forced(&self, slot: usize, data: &[u8], mut offsets: FxHashSet<usize>) -> Result<Option<Vec<u8>>> {
        let archive = Archive::parse_serial(data)?;
        let mut forced = Vec::new();
        for ((offset, _), name) in archive.members.into_iter().zip(archive.names) {
            let key = (slot, usize::try_from(offset)?);
            if offsets.remove(&key.1) {
                let &bytes = self.selected.get(&key).context("unselected C2 thin member")?;
                if !is_msvc_gl(bytes) {
                    forced.push((offset, name, bytes));
                }
            }
        }
        ensure!(offsets.is_empty(), "invalid C2 thin member offset");
        (!forced.is_empty()).then(|| rebuild(forced, &archive.index)).transpose()
    }
}

/// Whole archives need every member, including those without index entries.
/// Materialize one ordinary archive so the existing partitioner can separate
/// the IR from native objects, resources and short imports.
pub fn whole<'a>(path: &Path, data: &[u8], mut load: impl FnMut(&Path) -> Result<&'a [u8]>) -> Result<Vec<u8>> {
    let archive = Archive::parse_serial(data)?;
    let mut members = Vec::new();
    for ((offset, member), name) in archive.members.into_iter().zip(archive.names) {
        if let Member::Thin(external) = member {
            members.push((offset, name, read(path, external, &mut load)?.1));
        }
    }
    rebuild(members, &archive.index)
}
