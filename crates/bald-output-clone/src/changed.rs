//! Write only changed blocks of a checksummed cache file.
use bald_failure::Failure;
use std::fs::File;
use std::io;
use std::os::unix::fs::FileExt as _;
use std::path::Path;

/// APFS copies a cloned file's blocks at this size on write.
const BLOCK: usize = 16 << 10;

pub(super) struct Update<'a> {
    old_len: usize,
    ends: [(usize, Vec<u8>); 2],
    new_len: usize,
    runs: Vec<(usize, &'a [u8])>,
}

impl<'a> Update<'a> {
    pub(super) fn between(old: &[u8], new: &'a [u8]) -> Self {
        let mut runs = Vec::new();
        let common = old.len().min(new.len());
        let mut at = 0;
        while at < common {
            let end = (at + BLOCK).min(common);
            if old[at..end] != new[at..end] {
                // Runs of differing blocks go in one write.
                let mut run = end;
                while run < common && old[run..(run + BLOCK).min(common)] != new[run..(run + BLOCK).min(common)] {
                    run = (run + BLOCK).min(common);
                }
                runs.push((at, &new[at..run]));
                at = run;
            } else {
                at = end;
            }
        }
        if common < new.len() {
            runs.push((common, &new[common..]));
        }
        Self::new(old, new.len(), runs)
    }

    fn new(old: &[u8], new_len: usize, runs: Vec<(usize, &'a [u8])>) -> Self {
        let count = old.len().min(4096);
        let ends = [0, old.len() - count].map(|at| (at, old[at..at + count].to_vec()));
        Self { old_len: old.len(), ends, new_len, runs }
    }

    /// Another link may have replaced the file. Check its length, identity
    /// and trailing checksum again under the lock before reusing its bytes.
    fn matches(&self, file: &File) -> Result<(), Failure> {
        let metadata = file.metadata().map_err(|_| Failure::Io)?;
        if !metadata.is_file() || metadata.len() != self.old_len as u64 {
            return Err(Failure::Unproven);
        }
        let mut buffer = [0u8; 4096];
        for (at, bytes) in &self.ends {
            let part = &mut buffer[..bytes.len()];
            file.read_exact_at(part, *at as u64).map_err(|_| Failure::Io)?;
            if part != bytes {
                return Err(Failure::Unproven);
            }
        }
        Ok(())
    }

    fn lock_to_write(&self, path: &Path) -> Option<File> {
        let file = super::lock_unique(path)?;
        self.matches(&file).ok()?;
        Some(file)
    }

    fn write(&self, file: &File) -> io::Result<()> {
        for &(from, bytes) in &self.runs {
            file.write_all_at(bytes, from as u64)?;
        }
        if self.new_len != self.old_len {
            file.set_len(self.new_len as u64)?;
        }
        Ok(())
    }

    /// None when the file is no longer the one read or can be neither
    /// locked nor cloned. The caller then writes the whole file.
    pub(super) fn replace(&self, path: &Path) -> Option<io::Result<()>> {
        if let Some(file) = self.lock_to_write(path) {
            return Some(self.write(&file));
        }
        #[cfg(target_os = "macos")]
        return self.replace_clone(path);
        #[cfg(not(target_os = "macos"))]
        None
    }

    #[cfg(target_os = "macos")]
    fn replace_clone(&self, path: &Path) -> Option<io::Result<()>> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let source = File::open(path).ok()?;
        if !super::hold(&source) {
            return None;
        }
        self.matches(&source).ok()?;
        let mut name = path.as_os_str().to_owned();
        name.push(format!(".{}.{}.clone", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        let temporary = std::path::PathBuf::from(name);
        if !super::clone_to(&source, &temporary).ok()? {
            return None;
        }
        let result = (File::options().write(true).open(&temporary))
            .and_then(|file| self.write(&file))
            .and_then(|()| std::fs::rename(&temporary, path));
        if result.is_err() {
            let _ = std::fs::remove_file(&temporary);
        }
        Some(result)
    }
}

fn field_runs(fields: &[(usize, Vec<u8>)]) -> Vec<(usize, &[u8])> {
    let mut runs: Vec<_> = fields.iter().map(|(at, bytes)| (*at, bytes.as_slice())).collect();
    // Wasm excludes the output stamp from its checksum. A link stopped
    // after publishing this field must never leave the old, still correctly
    // checksummed member hashes under the new output's identity.
    if matches!(runs.first(), Some((0, _))) {
        runs.rotate_left(1);
    }
    runs
}

#[test]
fn publish_the_identity_only_after_the_payload_and_its_checksum() {
    let fields = [(0, vec![1]), (64, vec![2]), (96, vec![3])];
    let order = |fields: &[_]| field_runs(fields).into_iter().map(|(at, _)| at).collect::<Vec<_>>();
    assert_eq!(order(&fields), [64, 96, 0]);
    assert_eq!(order(&fields[1..]), [64, 96]);
    assert_eq!(order(&fields[..1]), [0]);
    assert!(order(&[]).is_empty());
}

/// The caller owns the field contents, so the mapped bytes can be released
/// before we need the write lock. Keep the open file for the rename fallback.
pub(super) fn fields(path: &Path, held: File, old: memmap2::Mmap, fields: &[(usize, Vec<u8>)]) -> io::Result<()> {
    let update = Update::new(&old, old.len(), field_runs(fields));
    drop(old);
    if held.unlock().is_ok()
        && let Some(result) = update.replace(path)
    {
        return result;
    }
    // Another writer may have changed even the open file during the
    // lock transition. Recheck its checksum before using its contents.
    if !super::hold(&held) || update.matches(&held).is_err() {
        return Err(io::Error::other("the mapped cache file changed before replacement"));
    }
    let mut next = vec![0; update.old_len];
    held.read_exact_at(&mut next, 0)?;
    drop(held);
    for &(at, bytes) in &update.runs {
        next[at..at + bytes.len()].copy_from_slice(bytes);
    }
    bald_atomic_write::replace(path, &next)
}
