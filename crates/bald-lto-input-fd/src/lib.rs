pub mod module;
#[cfg(unix)]
use anyhow::{Context, Result};
#[cfg(unix)]
use std::os::fd::{AsFd, BorrowedFd, OwnedFd};
/// An unnamed writable fd to stage a claimed file's bytes in.
///
/// The plugin API hands the plugin an fd plus an offset, and an archive
/// member has no standalone file to open — so the bytes need a file of their
/// own: `memfd_create` on Linux, elsewhere an immediately-unlinked temp file.
#[cfg(target_os = "linux")]
pub fn anon_fd() -> Result<OwnedFd> {
    use nix::sys::memfd::{MFdFlags, memfd_create};
    Ok(memfd_create(c"bald-lto-input", MFdFlags::MFD_CLOEXEC).map_err(std::io::Error::from)?)
}

/// A display name is never a path. Callers without verified backing
/// always supply the claim bytes themselves.
#[cfg(unix)]
pub fn claim_fd(_name: &str, data: &[u8]) -> Result<OwnedFd> {
    stage(data)
}

#[cfg(unix)]
fn stage(data: &[u8]) -> Result<OwnedFd> {
    use std::io::{Seek, Write};
    let mut file = std::fs::File::from(anon_fd()?);
    file.write_all(data).context("writing LTO input to memfd failed")?;
    file.rewind()?;
    Ok(file.into())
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

    /// Borrow a reopened input until its next release.
    pub fn open(&mut self, idx: usize, data: &[u8]) -> Result<Option<BorrowedFd<'_>>> {
        let Some(Some((source, fd))) = self.0.get_mut(idx) else { return Ok(None) };
        let fd: &OwnedFd = match fd {
            Some(fd) => fd,
            None => fd.insert(source.reopen(data)?),
        };
        Ok(Some(fd.as_fd()))
    }

    pub fn release(&mut self, idx: usize) {
        if let Some(Some((_, fd))) = self.0.get_mut(idx) {
            *fd = None;
        }
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
pub fn anon_fd() -> Result<OwnedFd> {
    use nix::fcntl::{FcntlArg, FdFlag, fcntl};
    use nix::unistd::{mkstemp, unlink};
    let (fd, path) = mkstemp("/tmp/bald-lto-input.XXXXXX").map_err(std::io::Error::from)?;
    // Unlink immediately so only the descriptor keeps the input alive.
    unlink(&path).map_err(std::io::Error::from)?;
    let flags = fcntl(&fd, FcntlArg::F_GETFD).map_err(std::io::Error::from)?;
    let flags = FdFlag::from_bits_retain(flags) | FdFlag::FD_CLOEXEC;
    fcntl(&fd, FcntlArg::F_SETFD(flags)).map_err(std::io::Error::from)?;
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
        #[cfg(not(any(target_os = "redox", target_os = "fuchsia", target_os = "solaris", target_os = "haiku")))]
        {
            use nix::sys::resource::{Resource::RLIMIT_NOFILE, getrlimit, setrlimit};
            if let Ok((soft, hard)) = getrlimit(RLIMIT_NOFILE)
                && soft < hard
            {
                let _ = setrlimit(RLIMIT_NOFILE, hard, hard);
            }
        }
        // nix does not expose sys::resource on these targets.
        #[cfg(any(target_os = "redox", target_os = "fuchsia", target_os = "solaris", target_os = "haiku"))]
        {
            let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
            // SAFETY: `limit` is a valid, writable rlimit record for both calls.
            unsafe {
                if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) == 0 && limit.rlim_cur < limit.rlim_max {
                    limit.rlim_cur = limit.rlim_max;
                    libc::setrlimit(libc::RLIMIT_NOFILE, &limit);
                }
            }
        }
    });
}

#[cfg(all(test, unix))]
mod tests {
    #[test]
    fn claimed_inputs_are_rewound_and_close_on_exec() {
        use nix::fcntl::{FcntlArg, FdFlag, fcntl};
        use std::io::{Read, Seek};
        for data in [b"".as_slice(), b"abc\0def"] {
            let fd = super::claim_fd("member.o", data).unwrap();
            let flags = FdFlag::from_bits_retain(fcntl(&fd, FcntlArg::F_GETFD).unwrap());
            assert!(flags.contains(FdFlag::FD_CLOEXEC));
            let mut file = std::fs::File::from(fd);
            assert_eq!(file.stream_position().unwrap(), 0);
            let mut actual = Vec::new();
            file.read_to_end(&mut actual).unwrap();
            assert_eq!(actual, data);
        }
    }

    #[test]
    #[cfg(not(any(target_os = "redox", target_os = "fuchsia", target_os = "solaris", target_os = "haiku")))]
    fn raises_the_soft_descriptor_limit_to_the_hard_one() {
        use nix::sys::resource::{Resource::RLIMIT_NOFILE, getrlimit, setrlimit};
        let (original, hard) = getrlimit(RLIMIT_NOFILE).unwrap();
        setrlimit(RLIMIT_NOFILE, hard.min(256), hard).unwrap();
        super::raise_fd_limit();
        let (soft, maximum) = getrlimit(RLIMIT_NOFILE).unwrap();
        setrlimit(RLIMIT_NOFILE, original, hard).unwrap();
        assert_eq!(maximum, hard);
        // macOS refuses a soft limit above OPEN_MAX.
        if cfg!(target_os = "linux") {
            assert_eq!(soft, hard);
        }
    }
}

#[cfg(all(kani, unix))]
mod backing_proof;

#[test]
#[cfg(unix)]
fn staging_descriptor_is_close_on_exec() {
    let fd = anon_fd().expect("create LTO staging descriptor");
    use nix::fcntl::{FcntlArg, FdFlag, fcntl};
    let flags = FdFlag::from_bits_retain(fcntl(&fd, FcntlArg::F_GETFD).unwrap());
    assert!(flags.contains(FdFlag::FD_CLOEXEC));
}
