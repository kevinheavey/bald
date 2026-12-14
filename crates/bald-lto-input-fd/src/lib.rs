pub mod module;
#[cfg(unix)]
use anyhow::{Result, bail};
#[cfg(target_os = "linux")]
use std::ffi::CString;
#[cfg(unix)]
use std::ffi::c_void;
#[cfg(unix)]
use std::os::fd::{AsRawFd, OwnedFd};
/// An unnamed writable fd to stage a claimed file's bytes in.
///
/// The plugin API hands the plugin an fd plus an offset, and an archive
/// member has no standalone file to open — so the bytes need a file of their
/// own: `memfd_create` on Linux, elsewhere an immediately-unlinked temp file.
#[cfg(target_os = "linux")]
pub fn anon_fd() -> Result<OwnedFd> {
    let cname = CString::new("bald-lto-input")?;
    // SAFETY: `cname` is a valid NUL-terminated name, and the returned raw fd
    // is immediately checked and transferred to one `OwnedFd`.
    let raw = unsafe { libc::memfd_create(cname.as_ptr(), libc::MFD_CLOEXEC) };
    if raw < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    // SAFETY: `raw` is a newly created, successful descriptor with no owner.
    Ok(unsafe { std::os::fd::FromRawFd::from_raw_fd(raw) })
}

/// A display name is never a path. Callers without verified backing
/// always supply the claim bytes themselves.
#[cfg(unix)]
pub fn claim_fd(_name: &str, data: &[u8]) -> Result<OwnedFd> {
    stage(data)
}

#[cfg(unix)]
fn stage(data: &[u8]) -> Result<OwnedFd> {
    let fd = anon_fd()?;
    let mut written = 0usize;
    while written < data.len() {
        // SAFETY: `fd` is live, and the remaining slice is a valid readable
        // pointer/length pair for this synchronous write.
        let n = unsafe { libc::write(fd.as_raw_fd(), data[written..].as_ptr() as *const c_void, data.len() - written) };
        if n <= 0 {
            bail!("writing LTO input to memfd failed");
        }
        written += usize::try_from(n).expect("positive write count fits usize");
    }
    // SAFETY: `fd` is live and exclusively staged by this function.
    if unsafe { libc::lseek(fd.as_raw_fd(), 0, libc::SEEK_SET) } < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    Ok(fd)
}

/// Descriptors for claimed inputs a plugin rereads through
/// `get_input_file` (LLVMgold), each open only from that call until its
/// `release_input_file`. Holding one per claim until the plugin finished ran
/// out of descriptors once a link claimed many archive members (GNU ld PR
/// 28040); reopening keeps offset 0, so module names stay the same.
#[cfg(unix)]
#[derive(Default)]
pub struct Reopen(Vec<Option<(module::Source, Option<OwnedFd>)>>);

#[cfg(unix)]
impl Reopen {
    pub fn retain(&mut self, idx: usize, source: module::Source) {
        if self.0.len() <= idx {
            self.0.resize_with(idx + 1, Default::default);
        }
        self.0[idx] = Some((source, None));
    }

    pub fn open(&mut self, idx: usize, data: &[u8]) -> Result<Option<std::os::fd::RawFd>> {
        let Some(Some((source, fd))) = self.0.get_mut(idx) else { return Ok(None) };
        let fd = match fd {
            Some(fd) => fd,
            None => fd.insert(source.reopen(data)?),
        };
        Ok(Some(fd.as_raw_fd()))
    }

    pub fn release(&mut self, idx: usize) {
        if let Some(Some((_, fd))) = self.0.get_mut(idx) {
            *fd = None;
        }
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
pub fn anon_fd() -> Result<OwnedFd> {
    let mut tmpl: Vec<u8> = b"/tmp/bald-lto-input.XXXXXX\0".to_vec();
    let raw = unsafe { libc::mkstemp(tmpl.as_mut_ptr().cast()) };
    if raw < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    let fd: OwnedFd = unsafe { std::os::fd::FromRawFd::from_raw_fd(raw) };
    // Unlink immediately: the open fd keeps the bytes alive, and nothing is
    // left behind to clean up on any exit path.
    unsafe { libc::unlink(tmpl.as_ptr().cast()) };
    let flags = unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_GETFD) };
    if flags < 0 || unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, flags | libc::FD_CLOEXEC) } < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    Ok(fd)
}

/// Raise the soft open-file limit to the hard one, once per process.
///
/// Plugins and the code generation they run open files of their own while
/// the linker holds its inputs open. GNU ld and lld raise the limit the same
/// way. A failure leaves it as it was.
#[cfg(unix)]
pub fn raise_fd_limit() {
    static RAISED: bald_par::OnceFlag = bald_par::OnceFlag::new();
    RAISED.call_once(|| {
        let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        // SAFETY: `limit` is a valid, writable rlimit record for both calls.
        unsafe {
            if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) == 0 && limit.rlim_cur < limit.rlim_max {
                limit.rlim_cur = limit.rlim_max;
                libc::setrlimit(libc::RLIMIT_NOFILE, &limit);
            }
        }
    });
}

#[cfg(all(test, unix))]
mod tests {
    #[test]
    fn raises_the_soft_descriptor_limit_to_the_hard_one() {
        let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        // SAFETY: `limit` is a valid, writable rlimit record for each call.
        unsafe {
            assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
            limit.rlim_cur = limit.rlim_max.min(256);
            assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &limit), 0);
            super::raise_fd_limit();
            assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
        }
        // macOS refuses a soft limit above OPEN_MAX; elsewhere it is raised.
        if cfg!(target_os = "linux") {
            assert_eq!(limit.rlim_cur, limit.rlim_max);
        }
    }
}

#[cfg(all(kani, unix))]
mod backing_proof;
