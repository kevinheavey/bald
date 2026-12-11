//! A fresh output's working file whose blocks a thread allocates while the
//! link processes its inputs, held for the output's open: ext4 took 15-32 ms
//! to allocate Chrome's 703 MB on a full disk, on the write's critical path.
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

/// A reserved file's allocation: running on its thread, or done and handed back.
enum Allocation {
    Running(JoinHandle<Option<std::fs::File>>),
    Done(std::fs::File),
}

impl Allocation {
    /// The reserved file once its allocation is done; none if it failed.
    fn finish(self) -> Option<std::fs::File> {
        match self {
            Self::Running(thread) => thread.join().ok().flatten(),
            Self::Done(file) => Some(file),
        }
    }
}

struct Held {
    working: PathBuf,
    /// The bytes requested so far.
    len: u64,
    allocation: Allocation,
}

/// One link's reservation, if it has one.
#[derive(Default)]
pub struct Reservation(Mutex<Option<Held>>);

impl Reservation {
    /// Hold `working`, a staged fresh working file whose first `len` bytes
    /// `allocation` is allocating; it hands the file back if that succeeded.
    pub fn hold(&self, working: &Path, len: u64, allocation: JoinHandle<Option<std::fs::File>>) {
        self.keep(working, len, Allocation::Running(allocation));
    }

    /// Hold `working` again: a reserved file taken back by a preparation that
    /// then left the output unprepared, its first `len` bytes allocated.
    pub fn hold_done(&self, working: &Path, len: u64, file: std::fs::File) {
        self.keep(working, len, Allocation::Done(file));
    }

    fn keep(&self, working: &Path, len: u64, allocation: Allocation) {
        let previous = self.lock().replace(Held { working: working.to_owned(), len, allocation });
        discard(previous);
    }

    /// The bytes the held reservation requested, if there is one.
    pub fn requested(&self) -> Option<u64> {
        self.lock().as_ref().map(|held| held.len)
    }

    /// Extend the held reservation to `len` bytes on a thread of its own,
    /// once its earlier allocation is done. If this allocation fails, the
    /// output's open allocates (and reports) what it lacks itself.
    pub fn grow(&self, len: u64) {
        let mut held = self.lock();
        let Some(Held { working, len: requested, allocation }) = held.take_if(|held| held.len < len) else {
            return;
        };
        // The thread takes the earlier allocation from here; if no thread
        // starts, it is still here to keep.
        let earlier = Arc::new(Mutex::new(Some(allocation)));
        let take = Arc::clone(&earlier);
        let extend = move || {
            let file = take.lock().ok()?.take()?.finish()?;
            allocate(&file, len);
            Some(file)
        };
        let (len, allocation) = match std::thread::Builder::new().name("bald-reserve".into()).spawn(extend) {
            Ok(allocation) => (len, Allocation::Running(allocation)),
            Err(_) => {
                let kept = earlier.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
                (requested, kept.expect("an unstarted thread leaves its allocation"))
            }
        };
        *held = Some(Held { working, len, allocation });
    }

    /// Give up the reservation of `working`, if held: another preparation is
    /// about to replace that working file, and the reserved file goes with it.
    pub fn release(&self, working: &Path) {
        let held = self.lock().take_if(|held| held.working == working);
        discard(held);
    }

    /// The reserved working file `working`, once its allocation is done; none
    /// if there is none or the allocation failed.
    pub fn take(&self, working: &Path) -> Option<std::fs::File> {
        let held = self.lock().take_if(|held| held.working == working)?;
        held.allocation.finish()
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Option<Held>> {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

/// Allocate `file`'s first `len` bytes, extending it; failure is left to the
/// output's open, which allocates the image again.
fn allocate(file: &std::fs::File, len: u64) {
    #[cfg(target_os = "linux")]
    if let Ok(len) = libc::off_t::try_from(len) {
        use std::os::fd::AsRawFd as _;
        // SAFETY: a plain allocation request on an owned file descriptor.
        unsafe { libc::fallocate(file.as_raw_fd(), 0, 0, len) };
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (file, len);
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
fn discard(held: Option<Held>) {
    let Some(Held { working, allocation, .. }) = held else {
        return;
    };
    let Some(file) = allocation.finish() else {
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
