//! C2 takes filenames, while Bald's input graph describes byte snapshots.
use super::verify::wide;
use anyhow::{Context, Result};
use bald_c2_inputs::Unit;
use bald_c2_inputs::resolver::Originals;
use std::fs::File;
use std::os::windows::fs::OpenOptionsExt;
use std::path::Path;

pub struct Source {
    pub path: Vec<u16>,
    _guard: Option<File>,
    pub staged: Option<memmap2::Mmap>,
}

impl Source {
    pub fn open(dir: &Path, inputs: Option<Originals<'_>>, unit: &Unit) -> Result<Self> {
        let ext = if unit.offset == 0 { "obj" } else { "lib" };
        let staged = || dir.join(format!("{}.{ext}", unit.input));
        let Some(inputs) = inputs else {
            // Verify selected units against the actual staged file, including
            // all archive ranges. Never trust a size from a helper manifest.
            let path = staged();
            let file = File::options().read(true).share_mode(1).open(&path)?;
            // SAFETY: the guard denies writes and deletion while mapped.
            let map = unsafe { memmap2::Mmap::map(&file) }?;
            return Ok(Self { path: wide(path)?, _guard: Some(file), staged: Some(map) });
        };
        let i = unit.input as usize;
        let data = inputs.bytes.get(i).context("invalid C2 input index")?;
        if let Some(path) = inputs.paths.and_then(|paths| paths.get(i))
            && let Some(source) = Self::pin(path, data)
        {
            return Ok(source);
        }
        let path = staged();
        std::fs::write(&path, data)?;
        Ok(Self { path: wide(path)?, _guard: None, staged: None })
    }

    fn pin(path: &Path, data: &[u8]) -> Option<Self> {
        // Resolve aliases first. FILE_SHARE_READ excludes writers and
        // replacement while C2 reopens the file. A pathname or timestamp
        // alone cannot prove that these are the bytes we validated.
        let path = path.canonicalize().ok()?;
        let file = File::options().read(true).share_mode(1).open(&path).ok()?;
        let meta = file.metadata().ok()?;
        if !meta.is_file() || meta.len() != data.len() as u64 {
            return None;
        }
        // SAFETY: the file is locked against writes and deletion for the
        // lifetime of this read-only comparison.
        let map = unsafe { memmap2::Mmap::map(&file) }.ok()?;
        if &map[..] != data {
            return None;
        }
        Some(Self { path: wide(path).ok()?, _guard: Some(file), staged: None })
    }
}

#[cfg(test)]
mod tests {
    use super::{Originals, Source, Unit};
    use std::fs::{self, File};

    #[test]
    fn reuse_requires_a_matching_snapshot_and_read_guard() {
        let dir = tempfile::tempdir().unwrap();
        let paths = [dir.path().join("input with spaces.lib")];
        let staged = dir.path().join("0.lib");
        let bytes = [b"original".as_slice()];
        let inputs = Originals { bytes: &bytes, paths: Some(&paths) };
        let mut unit = Unit::default();
        unit.offset = 1;
        let open = |inputs| Source::open(dir.path(), Some(inputs), &unit).unwrap();
        fs::write(&paths[0], bytes[0]).unwrap();
        let source = open(inputs);
        assert!(!staged.exists());
        assert!(File::options().write(true).open(&paths[0]).is_err());
        drop(source);
        let writer = File::options().write(true).open(&paths[0]).unwrap();
        drop(open(inputs));
        assert_eq!(fs::read(&staged).unwrap(), bytes[0]);
        drop(writer);
        fs::remove_file(&staged).unwrap();
        fs::write(&paths[0], b"modified").unwrap();
        drop(open(inputs));
        assert_eq!(fs::read(&staged).unwrap(), bytes[0]);
        fs::remove_file(&staged).unwrap();
        fs::write(&paths[0], bytes[0]).unwrap();
        drop(open(Originals { paths: None, ..inputs }));
        assert_eq!(fs::read(&staged).unwrap(), bytes[0]);
    }
}
