//! Write only changed blocks of a checksummed cache file.
use std::fs::File;
use std::io;
use std::os::unix::fs::{FileExt as _, MetadataExt as _, OpenOptionsExt as _};
use std::path::Path;

/// APFS copies a cloned file's blocks at this size on write.
const BLOCK: usize = 16 << 10;

pub(super) struct Update<'a> {
    old_len: usize,
    ends: [(usize, Vec<u8>); 2],
    new: &'a [u8],
    runs: Vec<(usize, usize)>,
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
                runs.push((at, run));
                at = run;
            } else {
                at = end;
            }
        }
        if common < new.len() {
            runs.push((common, new.len()));
        }
        let count = old.len().min(4096);
        let ends = [0, old.len() - count].map(|at| (at, old[at..at + count].to_vec()));
        Self { old_len: old.len(), ends, new, runs }
    }

    /// Another link may have replaced the file. Check its length, identity
    /// and trailing checksum again under the lock before reusing its bytes.
    fn matches(&self, file: &File) -> Option<()> {
        let metadata = file.metadata().ok()?;
        if !metadata.is_file() || metadata.len() != self.old_len as u64 {
            return None;
        }
        let mut buffer = [0u8; 4096];
        for (at, bytes) in &self.ends {
            let part = &mut buffer[..bytes.len()];
            file.read_exact_at(part, *at as u64).ok()?;
            if part != bytes {
                return None;
            }
        }
        Some(())
    }

    fn lock_to_write(&self, path: &Path) -> Option<File> {
        let flags = libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let file = File::options().read(true).write(true).custom_flags(flags).open(path).ok()?;
        file.try_lock().ok()?;
        if file.metadata().ok()?.nlink() != 1 {
            return None;
        }
        self.matches(&file)?;
        Some(file)
    }

    fn write(&self, file: &File) -> io::Result<()> {
        for &(from, to) in &self.runs {
            file.write_all_at(&self.new[from..to], from as u64)?;
        }
        if self.new.len() != self.old_len {
            file.set_len(self.new.len() as u64)?;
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
        self.matches(&source)?;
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
