//! Input files supplied directly by a test, without a frozen manifest.
//! The caller is responsible for preserving the files between link and check.
use std::fs;
use std::path::{Path, PathBuf};

pub struct Stage {
    pub image: Vec<u8>,
    pub objects: Vec<Vec<u8>>,
}

impl Stage {
    pub fn read(paths: &[PathBuf]) -> Result<Self, String> {
        let [image, objects @ ..] = paths else {
            return Err("missing image".into());
        };
        if objects.is_empty() {
            return Err("missing objects".into());
        }
        let read = |p: &PathBuf| fs::read(p).map_err(|e| format!("{}: {e}", p.display()));
        Ok(Self { image: read(image)?, objects: objects.iter().map(read).collect::<Result<_, _>>()? })
    }

    pub fn inputs(&self) -> Vec<&[u8]> {
        self.objects.iter().map(Vec::as_slice).collect()
    }
}

/// Each nonempty TSV row names an image and its ordered objects.
/// Resolve every relative path from the history's own directory.
pub fn history(path: &Path) -> Result<Vec<Stage>, String> {
    let rows = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let root = path.parent().ok_or("missing history directory")?;
    let mut stages = Vec::new();
    for row in rows.lines() {
        if row.split('\t').any(str::is_empty) || !row.contains('\t') {
            return Err("expected IMAGE<TAB>OBJECT...".into());
        }
        stages.push(Stage::read(&row.split('\t').map(|s| root.join(s)).collect::<Vec<_>>())?);
    }
    if stages.is_empty() {
        return Err("empty history".into());
    }
    Ok(stages)
}
