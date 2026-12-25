//! The outputs that a link put back, from copies kept beside its cache, where
//! the build had deleted them. If the link fails or is interrupted they go
//! again: left there, the last link's files would pass for this one's.
//!
//! Another process may put a file of its own at such a name meanwhile, so one
//! is removed only while it is the file that was put back.

use std::path::{Path, PathBuf};

/// Device and inode, or volume and file index, and on Linux when the file was
/// born: a new file there can have the inode of one just deleted. Elsewhere a
/// write can move that time (Wine, APFS), so it says nothing.
type Identity = (u64, u64, (i64, u32));

/// A file that this link put back. An interrupt removes it until
/// [`Made::keep`], where [`remove_all`] is called for one.
pub struct Made {
    path: PathBuf,
    identity: Identity,
}

impl Made {
    /// The file that was just put back at `path`.
    pub fn at(path: &Path) -> Option<Self> {
        let made = Self { path: path.to_owned(), identity: identity(path)? };
        interrupt::note(&made);
        Some(made)
    }

    /// The link is good: from now on an interrupt leaves the file.
    pub fn keep(&self) {
        interrupt::forget(&self.path);
    }

    /// The link failed.
    pub fn remove(self) {
        remove(&self.path, self.identity);
        // Only now: an interrupt between the two must still remove it.
        self.keep();
    }
}

/// Remove what was made at `path`, if it is still that.
fn remove(path: &Path, made: Identity) {
    if identity(path) != Some(made) {
        return;
    }
    let removed = std::fs::remove_file(path);
    // Windows does not delete a file that the link still maps, but renames it: to a
    // working name, which a later link's sweep removes. (Wine deletes it once unmapped.)
    #[cfg(windows)]
    if removed.is_err()
        && let Some(name) = path.file_name().and_then(|name| name.to_str())
    {
        let _ = std::fs::rename(path, path.with_file_name(format!(".{name}.bald-{}-0", std::process::id())));
    }
    #[cfg(not(windows))]
    drop(removed);
}

#[cfg(unix)]
fn identity(path: &Path) -> Option<Identity> {
    use std::os::unix::ffi::OsStrExt as _;
    interrupt::identity(&std::ffi::CString::new(path.as_os_str().as_bytes()).ok()?)
}

#[cfg(windows)]
fn identity(path: &Path) -> Option<Identity> {
    use std::os::windows::fs::OpenOptionsExt as _;
    // FILE_FLAG_OPEN_REPARSE_POINT: not what a link there names.
    let file = std::fs::OpenOptions::new().read(true).custom_flags(0x0020_0000).open(path).ok()?;
    bald_input_name::windows_file_identity(&file).map(|identity| (identity.device, identity.inode, (0, 0)))
}

/// Remove the files put back and not kept, from a signal handler: it only
/// loads atomics and calls statx or lstat, and unlink.
#[cfg(unix)]
pub fn remove_all() {
    interrupt::remove_all();
}

#[cfg(unix)]
mod interrupt {
    use super::{Identity, Made};
    use std::ffi::{CStr, CString};
    use std::os::unix::ffi::OsStrExt as _;
    use std::path::Path;
    use std::sync::atomic::{AtomicPtr, Ordering};

    struct Noted {
        path: CString,
        identity: Identity,
    }

    /// A signal handler calls this too.
    #[cfg(target_os = "linux")]
    pub fn identity(path: &CStr) -> Option<Identity> {
        use rustix::fs::{AtFlags, CWD, StatxFlags, statx};
        let now = statx(CWD, path, AtFlags::SYMLINK_NOFOLLOW, StatxFlags::INO | StatxFlags::BTIME).ok()?;
        let device = (u64::from(now.stx_dev_major) << 32) | u64::from(now.stx_dev_minor);
        Some((device, now.stx_ino, (now.stx_btime.tv_sec, now.stx_btime.tv_nsec)))
    }

    /// A signal handler calls this too.
    #[cfg(not(target_os = "linux"))]
    #[allow(clippy::unnecessary_cast, reason = "narrower on some systems")]
    pub fn identity(path: &CStr) -> Option<Identity> {
        let now = nix::sys::stat::lstat(path).ok()?;
        Some((now.st_dev as u64, now.st_ino as u64, (0, 0)))
    }

    /// A link puts back its image, its PDB and an import library at most.
    static NOTED: [AtomicPtr<Noted>; 8] = [const { AtomicPtr::new(std::ptr::null_mut()) }; 8];

    pub fn note(made: &Made) {
        let Ok(path) = CString::new(made.path.as_os_str().as_bytes()) else { return };
        // Never freed: a handler can be reading it when its place is cleared.
        let noted = Box::into_raw(Box::new(Noted { path, identity: made.identity }));
        let _ = (NOTED.iter()).find(|place| {
            place.compare_exchange(std::ptr::null_mut(), noted, Ordering::AcqRel, Ordering::Relaxed).is_ok()
        });
    }

    fn noted(place: &'static AtomicPtr<Noted>) -> Option<&'static Noted> {
        // SAFETY: only `note` fills the places, with boxes never freed.
        unsafe { place.load(Ordering::Acquire).as_ref() }
    }

    pub fn forget(path: &Path) {
        for place in &NOTED {
            if noted(place).is_some_and(|noted| noted.path.as_bytes() == path.as_os_str().as_bytes()) {
                place.store(std::ptr::null_mut(), Ordering::Release);
            }
        }
    }

    pub fn remove_all() {
        for noted in NOTED.iter().filter_map(noted) {
            // Neither call allocates for a CStr.
            let path = noted.path.as_c_str();
            if identity(path) == Some(noted.identity) {
                let _ = nix::unistd::unlink(path);
            }
        }
    }
}

/// What Ctrl-C, Ctrl-Break or a closed console does. Its handler runs on a
/// thread of its own, so it may lock, while the link's threads go on.
#[cfg(windows)]
pub mod interrupt {
    use super::{Identity, Made, remove};
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    /// Changes in progress, and in the high bit whether a handler has begun.
    pub(super) static CHANGES: AtomicUsize = AtomicUsize::new(0);
    pub(super) const INTERRUPTING: usize = 1 << (usize::BITS - 1);

    /// What a handler removes: files put back, and with no identity working
    /// files, whose names no other process uses.
    static NOTED: bald_par::Mutex<Vec<(PathBuf, Option<Identity>)>> = bald_par::Mutex::new(Vec::new());

    /// Held while a file is made or renamed and noted: the handler waits for
    /// it, and lets no other begin.
    pub struct Change(());

    impl Change {
        /// Does not return once an interrupt has begun.
        pub fn begin() -> Self {
            let change = Self(());
            if CHANGES.fetch_add(1, Ordering::AcqRel) & INTERRUPTING != 0 {
                drop(change);
                wait_for_the_end();
            }
            change
        }
    }

    impl Drop for Change {
        fn drop(&mut self) {
            CHANGES.fetch_sub(1, Ordering::Release);
        }
    }

    /// Let an active interrupt end the process.
    pub fn wait_if_interrupted() {
        if CHANGES.load(Ordering::Acquire) & INTERRUPTING != 0 {
            wait_for_the_end();
        }
    }

    /// Another thread ends the process, unless it was ended itself: longer than
    /// it takes in [`clean_up`], this one does.
    fn wait_for_the_end() -> ! {
        std::thread::sleep(Duration::from_secs(5));
        end()
    }

    /// End the process as Ctrl-C does by default, but with no code of a DLL or
    /// a thread's locals: that can wait for a lock of a thread already ended.
    pub fn end() -> ! {
        use windows_sys::Win32::Foundation::STATUS_CONTROL_C_EXIT;
        use windows_sys::Win32::System::Threading::{GetCurrentProcess, TerminateProcess};
        // SAFETY: a handle to this process, which needs no closing.
        unsafe { TerminateProcess(GetCurrentProcess(), STATUS_CONTROL_C_EXIT as u32) };
        std::process::abort()
    }

    pub(super) fn note(made: &Made) {
        NOTED.with(|noted| noted.push((made.path.clone(), Some(made.identity))));
    }

    pub fn remember(path: &Path) {
        NOTED.with(|noted| noted.push((path.to_owned(), None)));
    }

    pub fn forget(path: &Path) {
        NOTED.with(|noted| noted.retain(|(other, _)| other != path));
    }

    /// Handle the console's events, before the default handler does.
    pub fn install() {
        // SAFETY: the handler has the signature that Windows calls.
        unsafe { windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_console_event), 1) };
    }

    /// 0 leaves an event to the next handler.
    pub unsafe extern "system" fn on_console_event(event: u32) -> i32 {
        use windows_sys::Win32::System::Console::{CTRL_BREAK_EVENT, CTRL_C_EVENT, CTRL_CLOSE_EVENT};
        // A service's processes are told of a logoff or shutdown too, and go on.
        if ![CTRL_C_EVENT, CTRL_BREAK_EVENT, CTRL_CLOSE_EVENT].contains(&event) {
            return 0;
        }
        clean_up();
        end()
    }

    /// Let no change begin any more, and remove what the link made: before
    /// [`end`]. Does not return if another thread is at it.
    pub fn clean_up() {
        if CHANGES.fetch_or(INTERRUPTING, Ordering::AcqRel) & INTERRUPTING != 0 {
            wait_for_the_end();
        }
        // Not for one that stalls: it leaves at most a file for a later sweep.
        for _ in 0..1000 {
            if CHANGES.load(Ordering::Acquire) == INTERRUPTING {
                break;
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        for (path, made) in NOTED.with(std::mem::take) {
            match made {
                Some(made) => remove(&path, made),
                None => drop(std::fs::remove_file(&path)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Made;

    #[test]
    fn only_the_file_put_back_is_removed() {
        let dir = tempfile::tempdir().unwrap();
        let put = |name: &str| {
            let path = dir.path().join(name);
            std::fs::write(&path, b"kept").unwrap();
            (Made::at(&path).unwrap(), path)
        };
        assert!(Made::at(&dir.path().join("none")).is_none());
        let (made, path) = put("app.exe");
        // The link wrote to it before it failed.
        std::fs::write(&path, b"half a patch").unwrap();
        made.remove();
        assert!(!path.exists());
        // It is gone already, or another's file has its name.
        let (made, path) = put("app.dll");
        std::fs::remove_file(&path).unwrap();
        made.remove();
        let (made, path) = put("app.pdb");
        std::fs::write(dir.path().join("other"), b"kept").unwrap();
        std::fs::rename(dir.path().join("other"), &path).unwrap();
        made.remove();
        assert!(path.exists());
        // The same, by deleting it first: the new file can have its inode.
        // Some file systems do not say when a file was born.
        #[cfg(target_os = "linux")]
        for _ in 0..if path.metadata().unwrap().created().is_ok() { 20 } else { 0 } {
            let (made, path) = put("app.map");
            std::fs::remove_file(&path).unwrap();
            // Birth times come from a clock that ticks every few milliseconds.
            std::thread::sleep(std::time::Duration::from_millis(15));
            std::fs::write(&path, b"kept").unwrap();
            made.remove();
            assert!(path.exists());
        }
        #[cfg(unix)]
        {
            let (made, path) = put("app.lib");
            // Made while the file still has its inode.
            std::os::unix::fs::symlink("app.pdb", dir.path().join("link")).unwrap();
            std::fs::rename(dir.path().join("link"), &path).unwrap();
            made.remove();
            assert!(path.is_symlink());
        }
    }

    /// Whatever became of the thread that began to end the process.
    #[cfg(windows)]
    #[test]
    fn a_held_thread_does_not_wait_for_ever() {
        const CHILD: &str = "BALD_TEST_HELD_THREAD";
        if std::env::var_os(CHILD).is_some() {
            use super::interrupt::{CHANGES, Change, INTERRUPTING};
            CHANGES.fetch_or(INTERRUPTING, std::sync::atomic::Ordering::AcqRel);
            let _change = Change::begin();
            unreachable!();
        }
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "tests::a_held_thread_does_not_wait_for_ever"])
            .env(CHILD, "1")
            .spawn()
            .unwrap();
        let start = std::time::Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if start.elapsed().as_secs() > 20 {
                child.kill().unwrap();
                panic!("still there");
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        assert_eq!(status.code(), Some(0xC000_013A_u32 as i32));
    }

    #[cfg(unix)]
    #[test]
    fn an_interrupt_removes_what_is_not_kept() {
        let dir = tempfile::tempdir().unwrap();
        let [kept, gone, other] = ["kept", "gone", "other"].map(|name| dir.path().join(name));
        let made = [&kept, &gone, &other].map(|path| {
            std::fs::write(path, b"copy").unwrap();
            Made::at(path).unwrap()
        });
        made[0].keep();
        std::fs::write(dir.path().join("new"), b"copy").unwrap();
        std::fs::rename(dir.path().join("new"), &other).unwrap();
        super::remove_all();
        assert!(kept.exists() && !gone.exists() && other.exists());
    }
}
