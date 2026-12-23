use std::path::Path;

// The high bit stops new changes once a handler begins cleanup. Each active
// change blocks the handled signals on its own thread, so a handler on a
// different thread can wait for file creation and registration to finish.
#[cfg(unix)]
static CHANGES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
#[cfg(unix)]
const INTERRUPTING: usize = 1 << (usize::BITS - 1);

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod mask {
    pub type Mask = libc::c_ulong;
    const BLOCKED: Mask =
        (1 << (libc::SIGINT - 1)) | (1 << (libc::SIGTERM - 1)) | (1 << (libc::SIGHUP - 1)) | (1 << (libc::SIGBUS - 1));

    pub fn block() -> std::io::Result<Mask> {
        let mut previous = 0;
        // SAFETY: these Linux ABIs use an eight-byte kernel signal set. Both
        // pointers address initialized masks, and only this thread changes.
        let result =
            unsafe { libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_BLOCK, &BLOCKED, &mut previous, 8usize) };
        if result == -1 { Err(std::io::Error::last_os_error()) } else { Ok(previous) }
    }
    pub fn restore(previous: &Mask) {
        // SAFETY: restore this thread's previously saved kernel signal set.
        unsafe {
            libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_SETMASK, previous, std::ptr::null_mut::<Mask>(), 8usize);
        }
    }
}

#[cfg(all(unix, not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))))]
mod mask {
    use nix::sys::signal::{SigSet, Signal};

    pub type Mask = SigSet;

    pub fn block() -> std::io::Result<Mask> {
        let signals: SigSet = [Signal::SIGINT, Signal::SIGTERM, Signal::SIGHUP, Signal::SIGBUS].into_iter().collect();
        // Reuse the initialized set for the output buffer, saving a second sigemptyset.
        let mut previous = signals;
        // pthread_sigmask returns positive errors. The nix 0.32 wrapper only detects -1.
        // SAFETY: SigSet is transparent over sigset_t. The two sets are distinct,
        // and on success pthread_sigmask writes this thread's old mask into previous.
        let error = unsafe { libc::pthread_sigmask(libc::SIG_BLOCK, signals.as_ref(), (&raw mut previous).cast()) };
        if error == 0 { Ok(previous) } else { Err(std::io::Error::from_raw_os_error(error)) }
    }

    pub fn restore(previous: &Mask) {
        let _ = previous.thread_set_mask();
    }
}

/// Keep a working-file mutation and its cleanup registration together.
/// The guard must stay on the thread whose signal mask it changes.
pub struct WorkingFileGuard {
    #[cfg(unix)]
    previous: mask::Mask,
    _thread: std::marker::PhantomData<*mut ()>,
}

impl WorkingFileGuard {
    pub fn new() -> std::io::Result<Self> {
        #[cfg(unix)]
        {
            use std::sync::atomic::Ordering;
            let guard = Self { previous: mask::block()?, _thread: std::marker::PhantomData };
            if CHANGES.fetch_add(1, Ordering::AcqRel) & INTERRUPTING != 0 {
                drop(guard);
                return Err(std::io::ErrorKind::Interrupted.into());
            }
            Ok(guard)
        }
        #[cfg(not(unix))]
        Ok(Self { _thread: std::marker::PhantomData })
    }
}

impl Drop for WorkingFileGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            CHANGES.fetch_sub(1, std::sync::atomic::Ordering::Release);
            mask::restore(&self.previous);
        }
    }
}

/// Working files to unlink if this process is interrupted. A signal handler
/// may neither lock nor allocate, so each path is a C string built (and
/// never freed) when the file is staged, published in a fixed slot.
#[cfg(unix)]
mod slots {
    use std::ffi::{CStr, CString, c_char};
    use std::mem::ManuallyDrop;
    use std::sync::atomic::{AtomicPtr, Ordering};

    const SLOTS: usize = 64;
    static WORKING: [AtomicPtr<c_char>; SLOTS] = [const { AtomicPtr::new(std::ptr::null_mut()) }; SLOTS];

    pub fn remember(working: &std::path::Path) {
        use std::os::unix::ffi::OsStrExt as _;
        let Ok(path) = CString::new(working.as_os_str().as_bytes()) else {
            return;
        };
        // A handler can still be reading the path after its slot is cleared.
        let path = ManuallyDrop::new(path);
        let ptr = path.as_ptr().cast_mut();
        for slot in &WORKING {
            if slot.compare_exchange(std::ptr::null_mut(), ptr, Ordering::AcqRel, Ordering::Relaxed).is_ok() {
                return;
            }
        }
        // No slot was free, so nobody can be reading this path.
        drop(ManuallyDrop::into_inner(path));
    }

    /// Async-signal-safe.
    fn published(slot: &'static AtomicPtr<c_char>) -> Option<&'static CStr> {
        let path = slot.load(Ordering::Acquire);
        // SAFETY: only `remember` fills slots, with NUL-terminated strings
        // that are never freed once published.
        (!path.is_null()).then(|| unsafe { CStr::from_ptr(path) })
    }

    pub fn forget(working: &std::path::Path) {
        use std::os::unix::ffi::OsStrExt as _;
        let wanted = working.as_os_str().as_bytes();
        for slot in &WORKING {
            if published(slot).is_some_and(|path| path.to_bytes() == wanted) {
                slot.store(std::ptr::null_mut(), Ordering::Release);
            }
        }
    }

    /// Why a working file has no room to grow, if one has none.
    pub fn exhausted() -> Option<libc::c_int> {
        WORKING.iter().filter_map(published).find_map(bald_process_lifetime::room::exhausted)
    }

    /// Async-signal-safe: atomic loads and unlink(2).
    pub fn unlink_all() {
        for slot in &WORKING {
            if let Some(path) = published(slot) {
                // A moved-back output can already be staged. Give rollback
                // the actual claimed name before unlinking it.
                if let Some(rollback) = super::ROLLBACK.get() {
                    rollback(Some(path));
                }
                // The CStr path lets nix call unlink without allocating.
                let _ = nix::unistd::unlink(path);
            }
        }
    }
}

/// Register an owned working file while a WorkingFileGuard is held.
pub fn remember(working: &Path) {
    #[cfg(unix)]
    slots::remember(working);
    #[cfg(not(unix))]
    let _ = working;
}

/// Stop registering a published or discarded working file for interrupt cleanup.
pub fn forget(working: &Path) {
    #[cfg(unix)]
    slots::forget(working);
    #[cfg(not(unix))]
    let _ = working;
}

/// Optional rollback for a moved output. Register it after the rename succeeds
/// and before dropping the [`WorkingFileGuard`]. The signal handler waits for
/// all guards to finish. The callback must be async-signal-safe.
#[cfg(unix)]
pub static ROLLBACK: bald_par::Once<fn(Option<&std::ffi::CStr>)> = bald_par::Once::new();

#[cfg(unix)]
extern "C" fn on_interrupt(signal: libc::c_int) {
    use std::sync::atomic::Ordering;
    let before = CHANGES.fetch_or(INTERRUPTING, Ordering::AcqRel);
    // Other threads may fault on the same full file system; one tells of it.
    if signal == libc::SIGBUS && before & INTERRUPTING != 0 {
        wait_for_termination();
    }
    while CHANGES.load(Ordering::Acquire) & !INTERRUPTING != 0 {
        std::hint::spin_loop();
    }
    let full = if signal == libc::SIGBUS { slots::exhausted() } else { None };
    if let Some(rollback) = ROLLBACK.get() {
        rollback(None);
    }
    slots::unlink_all();
    bald_process_lifetime::room::fail(full);
    bald_process_lifetime::unix::reraise(signal);
}

/// Let an active signal handler terminate the process before normal exit.
/// Call after link work and its scoped working-file guards have finished.
#[inline]
pub fn wait_for_active_interrupt() {
    #[cfg(unix)]
    if CHANGES.load(std::sync::atomic::Ordering::Acquire) & INTERRUPTING != 0 {
        wait_for_termination();
    }
}

#[cfg(unix)]
#[cold]
fn wait_for_termination() -> ! {
    loop {
        nix::unistd::pause();
    }
}

/// Unlink this process's working files, then die of the signal, if it is
/// interrupted or its output mapping faults (SIGBUS; a full file system is an
/// error like any other). Install before forking: the link process inherits
/// it, and the fork parent installs its own.
pub fn remove_working_files_on_interrupt() {
    #[cfg(unix)]
    {
        use nix::sys::signal::{SaFlags, SigAction, SigHandler, SigSet, Signal};
        let action: libc::sigaction =
            SigAction::new(SigHandler::Handler(on_interrupt), SaFlags::empty(), SigSet::empty()).into();
        for signal in [Signal::SIGINT, Signal::SIGTERM, Signal::SIGHUP, Signal::SIGBUS] {
            // SAFETY: the handler only performs async-signal-safe calls.
            // No previous action is needed on the one-shot startup path.
            unsafe { libc::sigaction(signal as libc::c_int, &action, std::ptr::null_mut()) };
        }
    }
}

/// After a successful link: remove what earlier links of `paths`, killed
/// outright, left beside them (`.<name>.bald-<pid>[-<n>]` working files, and
/// `.<name>.bald-old-<pid>[-<n>]` previous outputs, which go back to their path
/// when it is empty). Only files of processes that no longer exist are
/// touched, so concurrent links of the same output keep theirs, and only
/// once unmodified for `STALE`: a pid names a process only within one pid
/// namespace, and a link in another container sharing the directory would
/// look dead.
pub fn sweep_leftovers(paths: &[std::path::PathBuf]) {
    sweep(paths, usize::MAX);
}

fn sweep(paths: &[std::path::PathBuf], limit: usize) {
    for path in paths {
        let (Some(directory), Some(name)) = (path.parent(), path.file_name()) else {
            continue;
        };
        let directory = if directory.as_os_str().is_empty() { Path::new(".") } else { directory };
        let mut prefix = crate::working_prefix(name);
        prefix.push(".bald-");
        let Some(prefix) = prefix.to_str() else {
            continue;
        };
        for entry in names_with_prefix(directory, prefix, limit) {
            let rest = &entry[prefix.len()..];
            let (aside, tag) = match rest.strip_prefix("old-") {
                Some(tag) => (true, tag),
                None => (false, rest),
            };
            // `<pid>`, or `<pid>-<n>` for a second link of the path in one
            // process (see `Staging::working_path`).
            let pid = tag.split_once('-').map_or(tag, |(pid, _)| pid);
            let Ok(pid) = pid.parse::<u32>() else {
                continue;
            };
            let leftover = directory.join(&entry);
            if pid == std::process::id() || alive(pid) || !stale(&leftover) {
                continue;
            }
            if aside && std::fs::symlink_metadata(path).is_err() {
                let _ = std::fs::rename(&leftover, path);
            } else {
                let _ = std::fs::remove_file(&leftover);
            }
        }
    }
}

/// Sweep after releasing the parent. Windows can filter by name in the filesystem.
pub fn start_sweep(paths: &[std::path::PathBuf], forked: bool, device: bool) -> Option<std::thread::JoinHandle<()>> {
    if !forked {
        if cfg!(windows) {
            sweep_leftovers(paths);
        }
        return None;
    }
    if device {
        // Tensile links 82k kernels into one directory. A full scan per
        // image is quadratic. Bound the search for *other* dead processes'
        // files to about a buffer of names, on this teardown thread.
        // Our own working files and rollback always use exact paths.
        sweep(paths, 128);
        return None;
    }
    let swept = paths.to_vec();
    let thread = std::thread::Builder::new().name("bald-sweep".into()).spawn(move || sweep_leftovers(&swept));
    thread.map_err(|_| sweep_leftovers(paths)).ok()
}

/// How long a dead link's leftover must be untouched before it is removed.
const STALE: std::time::Duration = std::time::Duration::from_secs(10 * 60);

fn stale(leftover: &Path) -> bool {
    std::fs::symlink_metadata(leftover)
        .and_then(|metadata| metadata.modified())
        .ok()
        .and_then(|modified| modified.elapsed().ok())
        .is_some_and(|age| age >= STALE)
}

/// Names in `directory` starting with `prefix`. Windows filters them in the
/// file system, so a large build directory costs nothing to search.
fn names_with_prefix(directory: &Path, prefix: &str, limit: usize) -> Vec<String> {
    #[cfg(windows)]
    {
        let _ = limit;
        use std::os::windows::ffi::OsStrExt as _;
        use windows_sys::Win32::Storage::FileSystem::{FindClose, FindFirstFileW, FindNextFileW, WIN32_FIND_DATAW};
        let pattern: Vec<u16> = directory.join(format!("{prefix}*")).as_os_str().encode_wide().chain(Some(0)).collect();
        let mut names = Vec::new();
        // SAFETY: a NUL-terminated pattern and a zeroed find-data record the
        // calls fill; the handle is closed below.
        unsafe {
            let mut data = WIN32_FIND_DATAW::default();
            let handle = FindFirstFileW(pattern.as_ptr(), &mut data);
            if handle == windows_sys::Win32::Foundation::INVALID_HANDLE_VALUE {
                return names;
            }
            loop {
                let end = data.cFileName.iter().position(|&c| c == 0).unwrap_or(260);
                names.push(String::from_utf16_lossy(&data.cFileName[..end]));
                if FindNextFileW(handle, &mut data) == 0 {
                    break;
                }
            }
            FindClose(handle);
        }
        names
    }
    #[cfg(not(windows))]
    {
        std::fs::read_dir(directory)
            .into_iter()
            .flatten()
            .take(limit)
            .flatten()
            .filter_map(|entry| entry.file_name().into_string().ok())
            .filter(|name| name.starts_with(prefix))
            .collect()
    }
}

fn alive(pid: u32) -> bool {
    #[cfg(unix)]
    {
        let Ok(pid) = libc::pid_t::try_from(pid) else {
            return true;
        };
        use nix::{errno::Errno, sys::signal::kill, unistd::Pid};
        kill(Pid::from_raw(pid), None) != Err(Errno::ESRCH)
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::Foundation::{CloseHandle, STILL_ACTIVE};
        use windows_sys::Win32::System::Threading::{
            GetExitCodeProcess, OpenProcess, PROCESS_QUERY_LIMITED_INFORMATION,
        };
        // SAFETY: the handle, if any, is closed before returning.
        unsafe {
            let handle = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid);
            if handle.is_null() {
                // No such process, or one we may not inspect: only the former
                // is known dead.
                return std::io::Error::last_os_error().raw_os_error() != Some(87);
            }
            let mut code = 0u32;
            let running = GetExitCodeProcess(handle, &mut code) == 0 || code == STILL_ACTIVE as u32;
            CloseHandle(handle);
            running
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The pid of a process that has exited.
    fn dead_pid() -> u32 {
        let mut child = if cfg!(windows) {
            std::process::Command::new("cmd").args(["/c", "exit"]).spawn()
        } else {
            std::process::Command::new("true").spawn()
        }
        .unwrap();
        let pid = child.id();
        child.wait().unwrap();
        pid
    }

    #[cfg(unix)]
    #[test]
    fn bounded_sweep_limits_the_directory_read() {
        let dir = tempfile::tempdir().unwrap();
        for n in 0..5 {
            std::fs::write(dir.path().join(format!("file{n}")), b"").unwrap();
        }
        assert_eq!(names_with_prefix(dir.path(), "file", 2).len(), 2);
    }

    #[test]
    fn sweeping_removes_only_dead_links_leftovers() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("out.exe");
        std::fs::write(&path, b"current").unwrap();
        let (dead, live) = (dead_pid(), std::process::id());
        let name = |suffix: String| directory.path().join(format!(".out.exe.bald-{suffix}"));
        let write_old = |path: &Path, bytes: &[u8]| {
            std::fs::write(path, bytes).unwrap();
            let hour_ago = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
            std::fs::File::options().write(true).open(path).unwrap().set_modified(hour_ago).unwrap();
        };
        // A dead link's leftover written moments ago may belong to a live link
        // in another pid namespace: it is kept until it goes stale.
        std::fs::write(name(dead.to_string()), b"torn").unwrap();
        sweep_leftovers(std::slice::from_ref(&path));
        assert!(name(dead.to_string()).exists());

        write_old(&name(dead.to_string()), b"torn");
        write_old(&name(format!("old-{dead}")), b"previous");
        write_old(&name(live.to_string()), b"ours");
        sweep_leftovers(std::slice::from_ref(&path));
        assert!(!name(dead.to_string()).exists());
        // The output exists, so a dead link's previous output is dropped.
        assert!(!name(format!("old-{dead}")).exists());
        assert!(name(live.to_string()).exists());
        assert_eq!(std::fs::read(&path).unwrap(), b"current");

        // Killed mid-publish: the previous output goes back to its path.
        std::fs::remove_file(&path).unwrap();
        write_old(&name(format!("old-{dead}")), b"previous");
        sweep_leftovers(std::slice::from_ref(&path));
        assert_eq!(std::fs::read(&path).unwrap(), b"previous");
    }
}
