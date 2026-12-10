//! A fresh output's working file whose blocks a thread allocates while the
//! link processes its inputs, held for the output's open: ext4 took 15-32 ms
//! to allocate Chrome's 703 MB on a full disk, on the write's critical path.
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread::JoinHandle;

/// One link's reservation, if it has one.
#[derive(Default)]
pub struct Reservation(Mutex<Option<(PathBuf, JoinHandle<Option<std::fs::File>>)>>);

impl Reservation {
    /// Hold `working`, a staged fresh working file whose blocks `handle` is
    /// allocating; `handle` hands the file back if the allocation succeeded.
    pub fn hold(&self, working: &Path, handle: JoinHandle<Option<std::fs::File>>) {
        let previous = self.lock().replace((working.to_owned(), handle));
        discard(previous);
    }

    /// The reserved working file `working`, once its allocation is done; none
    /// if there is none or the allocation failed.
    pub fn take(&self, working: &Path) -> Option<std::fs::File> {
        let (_, handle) = self.lock().take_if(|(held, _)| held == working)?;
        handle.join().ok().flatten()
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Option<(PathBuf, JoinHandle<Option<std::fs::File>>)>> {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        discard(self.lock().take());
    }
}

/// Remove a reservation the link never opened (it failed first), if its
/// working file is still the one reserved.
fn discard(held: Option<(PathBuf, JoinHandle<Option<std::fs::File>>)>) {
    let Some((working, handle)) = held else {
        return;
    };
    let Ok(Some(file)) = handle.join() else {
        return;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let identity = |md: std::fs::Metadata| (md.dev(), md.ino());
        if file
            .metadata()
            .ok()
            .map(identity)
            .is_some_and(|ours| std::fs::metadata(&working).ok().map(identity) == Some(ours))
        {
            drop(std::fs::remove_file(&working));
        }
    }
    #[cfg(not(unix))]
    drop((working, file));
}
