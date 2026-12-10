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

#[cfg(windows)]
fn remove_reserved_file(working: &Path, reserved: &std::fs::File) {
    use std::os::windows::{fs::OpenOptionsExt as _, io::AsRawHandle as _};
    use windows_sys::Win32::Storage::FileSystem::{
        DELETE, FILE_DISPOSITION_INFO, FILE_FLAG_OPEN_REPARSE_POINT, FILE_READ_ATTRIBUTES, FILE_SHARE_READ,
        FILE_SHARE_WRITE, FileDispositionInfo, SetFileInformationByHandle,
    };

    let identity = |file: &std::fs::File| bald_input_name::windows_file_identity(file).map(|id| (id.device, id.inode));
    let Some(ours) = identity(reserved) else { return };
    // Inspect the directory entry itself and keep it from being renamed while
    // marking that same handle for deletion.
    let Ok(entry) = std::fs::OpenOptions::new()
        .access_mode(DELETE | FILE_READ_ATTRIBUTES)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(working)
    else {
        return;
    };
    if ours.1 != 0 && identity(&entry) == Some(ours) {
        let disposition = FILE_DISPOSITION_INFO { DeleteFile: true };
        // SAFETY: entry owns the live delete-capable handle, and the buffer
        // and its size describe the requested file information class.
        unsafe {
            SetFileInformationByHandle(
                entry.as_raw_handle().cast(),
                FileDispositionInfo,
                (&raw const disposition).cast(),
                size_of::<FILE_DISPOSITION_INFO>() as u32,
            );
        }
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
    #[cfg(windows)]
    remove_reserved_file(&working, &file);
    #[cfg(not(any(unix, windows)))]
    drop((working, file));
}
