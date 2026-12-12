//! The signal handler cannot take the link's rollback mutex. Publish a snapshot under
//! WorkingFileGuard so even an interrupt on return from rename sees it.
use std::ffi::CString;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::atomic::{AtomicPtr, Ordering};

struct Undo {
    output: CString,
    previous: CString,
    stamp: libc::stat,
}

static UNDO: AtomicPtr<Undo> = AtomicPtr::new(std::ptr::null_mut());

fn stamp(path: &std::ffi::CStr) -> Option<libc::stat> {
    let mut value = std::mem::MaybeUninit::uninit();
    // SAFETY: lstat initializes the record on success. The path is NUL terminated.
    unsafe { (libc::lstat(path.as_ptr(), value.as_mut_ptr()) == 0).then(|| value.assume_init()) }
}

pub(super) fn remember(output: &Path, previous: &Path) -> Option<u64> {
    let make = || {
        let output = CString::new(output.as_os_str().as_bytes()).ok()?;
        let previous = CString::new(previous.as_os_str().as_bytes()).ok()?;
        Some(Undo { stamp: stamp(&output)?, output, previous })
    };
    let _ = bald_output_stage::cleanup::ROLLBACK.set(restore);
    let undo = make();
    let changed = undo
        .as_ref()
        .map(|u| (u.stamp.st_ctime as u64).wrapping_mul(1_000_000_000).wrapping_add(u.stamp.st_ctime_nsec as u64));
    let new = undo.map_or(std::ptr::null_mut(), |undo| Box::into_raw(Box::new(undo)));
    let old = UNDO.swap(new, Ordering::AcqRel);
    if !old.is_null() {
        // SAFETY: the guard excludes the only reader, and swap takes ownership.
        unsafe { drop(Box::from_raw(old)) };
    }
    changed
}

fn restore(staged: Option<&std::ffi::CStr>) {
    // SAFETY: cleanup has drained every guard and prevents new changes.
    let Some(undo) = (unsafe { UNDO.load(Ordering::Acquire).as_ref() }) else { return };
    let path = staged.unwrap_or(&undo.output);
    let Some(now) = stamp(path) else { return };
    let was = &undo.stamp;
    if now.st_dev == was.st_dev
        && now.st_ino == was.st_ino
        && now.st_size == was.st_size
        // Staging renames the inode and changes ctime, but not mtime.
        && (staged.is_some() || (now.st_ctime == was.st_ctime && now.st_ctime_nsec == was.st_ctime_nsec))
        && now.st_mtime == was.st_mtime
        && now.st_mtime_nsec == was.st_mtime_nsec
    {
        // SAFETY: both paths remain live. Never overwrite a new build's file.
        unsafe {
            libc::syscall(
                libc::SYS_renameat2,
                libc::AT_FDCWD,
                path.as_ptr(),
                libc::AT_FDCWD,
                undo.previous.as_ptr(),
                libc::RENAME_NOREPLACE,
            );
        }
    }
}
