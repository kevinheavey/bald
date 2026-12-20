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
    // The handler passes a CStr so nix can call lstat without allocating.
    nix::sys::stat::lstat(path).ok()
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
        rename_new(path, &undo.previous);
    }
}

#[cfg(not(any(target_env = "gnu", target_arch = "x86")))]
pub(super) fn rename_new(from: &std::ffi::CStr, to: &std::ffi::CStr) -> bool {
    use rustix::fs::{CWD, RenameFlags, renameat_with};
    // With nonempty flags both non-GNU Linux backends issue a direct syscall.
    renameat_with(CWD, from, CWD, to, RenameFlags::NOREPLACE).is_ok()
}

#[cfg(target_env = "gnu")]
pub(super) fn rename_new(from: &std::ffi::CStr, to: &std::ffi::CStr) -> bool {
    use nix::fcntl::{AT_FDCWD, RenameFlags, renameat2};
    // The initial move used this glibc symbol before publishing rollback.
    // Passing C strings lets nix use the stored paths without allocating.
    renameat2(AT_FDCWD, from, AT_FDCWD, to, RenameFlags::RENAME_NOREPLACE).is_ok()
}

// Keep the raw syscall on other 32-bit x86 builds to avoid the first
// rustix call's potentially allocating vDSO lookup.
#[cfg(all(not(target_env = "gnu"), target_arch = "x86"))]
pub(super) fn rename_new(from: &std::ffi::CStr, to: &std::ffi::CStr) -> bool {
    // SAFETY: both paths are NUL-terminated and live throughout the syscall.
    unsafe {
        libc::syscall(
            libc::SYS_renameat2,
            libc::AT_FDCWD,
            from.as_ptr(),
            libc::AT_FDCWD,
            to.as_ptr(),
            libc::RENAME_NOREPLACE,
        ) == 0
    }
}

#[test]
fn rollback_leaves_a_competing_dangling_symlink_in_place() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("app.tmp");
    let previous = dir.path().join("app");
    std::fs::write(&output, b"old").unwrap();
    std::os::unix::fs::symlink("missing", &previous).unwrap();
    let from = CString::new(output.as_os_str().as_bytes()).unwrap();
    let to = CString::new(previous.as_os_str().as_bytes()).unwrap();
    assert!(stamp(&to).is_some());
    assert!(!super::rename_new(&output, &previous));
    assert!(!rename_new(&from, &to));
    assert_eq!(std::fs::read_link(&previous).unwrap(), Path::new("missing"));
    assert_eq!(std::fs::read(&output).unwrap(), b"old");
}
