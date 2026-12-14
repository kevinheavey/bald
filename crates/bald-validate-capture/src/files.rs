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
pub fn history(path: &Path) -> Result<Vec<Vec<PathBuf>>, String> {
    let rows = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let root = path.parent().ok_or("missing history directory")?;
    // A JSON list of path lists also admits Linux paths containing tabs and newlines.
    // Resolve paths now, load each stage only after its predecessor has passed.
    let paths: Vec<Vec<String>> = if path.extension().is_some_and(|ext| ext == "json") {
        serde_json::from_str(&rows).map_err(|e| format!("history: {e}"))?
    } else {
        rows.lines().map(|row| row.split('\t').map(str::to_owned).collect()).collect()
    };
    let mut stages = Vec::new();
    for row in paths {
        if row.iter().any(String::is_empty) || row.len() < 2 {
            return Err("expected IMAGE<TAB>OBJECT...".into());
        }
        stages.push(row.into_iter().map(|s| root.join(s)).collect());
    }
    if stages.is_empty() {
        return Err("empty history".into());
    }
    Ok(stages)
}

/// A pinned capture requested on the command line. The final image is
/// named first. Repeated --after pairs list its predecessors oldest first.
pub struct Capture {
    directory: PathBuf,
    pin: String,
}

impl Capture {
    pub fn directory(&self) -> &Path {
        &self.directory
    }

    pub fn pin(&self) -> &str {
        &self.pin
    }

    /// Discard the previous image before reading the next. Only an exact
    /// match against a newly authenticated blob can share its allocation.
    pub fn load(&self, previous: Option<crate::Replay>) -> Result<crate::Replay, String> {
        let inputs = previous.map(|saved| saved.invocation);
        crate::replay_reusing(&self.directory, &self.pin, inputs.as_ref())
            .map_err(|why| format!("{}: {why}", self.directory.display()))
    }
}

pub fn captures(mut args: impl Iterator<Item = std::ffi::OsString>) -> Result<(Capture, Vec<Capture>), String> {
    let pair = |args: &mut dyn Iterator<Item = std::ffi::OsString>| {
        let directory = PathBuf::from(args.next().ok_or("expected capture directory")?);
        let pin = args.next().and_then(|s| s.into_string().ok()).ok_or("expected capture digest")?;
        if directory.as_os_str().is_empty() || !crate::hash_name(&pin) {
            return Err("expected capture directory and SHA-256 digest");
        }
        Ok(Capture { directory, pin })
    };
    let latest = pair(&mut args)?;
    let mut stages = Vec::new();
    while let Some(flag) = args.next() {
        if flag != "--after" {
            return Err("expected --after DIR SHA256".into());
        }
        stages.push(pair(&mut args)?);
    }
    stages.push(latest);
    Ok((stages.remove(0), stages))
}
