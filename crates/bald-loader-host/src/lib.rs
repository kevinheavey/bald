//! Handoff to the Wasm plugin host without re-expanding response files.
#![cfg(target_os = "linux")]
use anyhow::{Context, Result, ensure};
use bald_response::Arguments;
use nix::fcntl::{FcntlArg, FdFlag, fcntl};
use nix::sys::memfd::{MFdFlags, memfd_create};
use std::io::{Read as _, Seek as _, Write as _};
use std::os::fd::{AsRawFd as _, FromRawFd as _};
use std::os::unix::process::CommandExt;
use std::sync::atomic::{AtomicBool, Ordering};

static ENABLED: AtomicBool = AtomicBool::new(false);
static ARGUMENTS: bald_par::Once<Arguments> = bald_par::Once::new();
static OPTIONAL: AtomicBool = AtomicBool::new(false);
static ELIGIBLE: AtomicBool = AtomicBool::new(false);
static REPLAYED: AtomicBool = AtomicBool::new(false);
const COMPANION: &str = "bald-wasm-lto";
const REPLAY_OPTION: &str = "--bald-internal-expanded-arguments-fd=";
const MAGIC: &[u8] = b"bald-expanded-arguments\0";

/// Configure before argument retention, libraries or worker threads exist.
#[cfg(all(target_env = "gnu", target_feature = "crt-static"))]
pub fn configure() {
    ENABLED.store(true, Ordering::Relaxed);
    bald_dynamic_library::library::set_process_loader_host(exec);
}

/// Offer an optimized host without requiring it for standalone dynamic installs.
pub fn configure_optional() {
    OPTIONAL.store(true, Ordering::Relaxed);
    ENABLED.store(true, Ordering::Relaxed);
    bald_dynamic_library::library::set_optional_process_loader_host(|| {
        static ATTEMPTED: AtomicBool = AtomicBool::new(false);
        if !ATTEMPTED.swap(true, Ordering::Relaxed) && ELIGIBLE.load(Ordering::Relaxed) && companion_path()?.is_file() {
            exec()?;
        }
        Ok(())
    });
}

/// Decide at the first actual LTO input whether an extra startup can pay off.
/// Native-object links never call this; required handoffs ignore the hint.
pub fn prepare_optional_handoff(eligible: impl FnOnce() -> bool) {
    if OPTIONAL.load(Ordering::Relaxed) {
        ELIGIBLE.store(eligible(), Ordering::Relaxed);
    }
}

// A configured frontend is one-shot. Move its existing buffers into process-
// lifetime storage without copying tokens; exec may need them from a worker.
pub enum Retained {
    Local(Arguments),
    Process(&'static Arguments),
}
impl AsRef<Arguments> for Retained {
    fn as_ref(&self) -> &Arguments {
        match self {
            Self::Local(arguments) => arguments,
            Self::Process(arguments) => arguments,
        }
    }
}

pub fn retain(arguments: Arguments) -> Retained {
    if ENABLED.load(Ordering::Relaxed) {
        Retained::Process(ARGUMENTS.get_or_init(|| arguments))
    } else {
        Retained::Local(arguments)
    }
}

fn snapshot(arguments: &Arguments) -> Result<std::fs::File> {
    let mut file = match memfd_create(c"bald-expanded-arguments", MFdFlags::MFD_CLOEXEC) {
        Ok(fd) => std::fs::File::from(fd),
        // Older kernels or seccomp policies may not provide memfd_create.
        Err(_) => tempfile::tempfile().context("creating anonymous argument snapshot")?,
    };
    if file.as_raw_fd() < 3 {
        // Leave closed stdio slots closed in the companion.
        let private = rustix::io::fcntl_dupfd_cloexec(&file, 3).context("creating private argument descriptor")?;
        file = std::fs::File::from(private);
    }
    {
        let mut writer = std::io::BufWriter::new(&mut file);
        writer.write_all(MAGIC)?;
        for argument in arguments.iter() {
            ensure!(!argument.contains('\0'), "NUL in expanded argument");
            writer.write_all(argument.as_bytes())?;
            writer.write_all(&[0])?;
        }
        writer.flush()?;
    }
    file.rewind()?;
    Ok(file)
}

/// Restore the expanded command line in a one-shot companion entry point.
/// # Safety
/// A descriptor named by the private replay option must be unowned by Rust;
/// this function takes ownership of the descriptor inherited through exec.
pub unsafe fn replay(arguments: Arguments) -> bald_error_core::Result<Arguments> {
    let fd = {
        let mut tokens = arguments.iter();
        let fd = tokens.next().and_then(|arg| arg.strip_prefix(REPLAY_OPTION));
        if tokens.next().is_some() { None } else { fd }
    };
    let Some(fd) = fd else {
        return Ok(arguments);
    };
    let restore = || -> Result<Arguments> {
        let fd: i32 = fd.parse().context("invalid expanded-argument descriptor")?;
        ensure!(fd >= 3, "expanded arguments require a private descriptor");
        // SAFETY: fcntl checks this inherited fd before transferring ownership.
        ensure!(unsafe { libc::fcntl(fd, libc::F_GETFD) } >= 0, "closed expanded-argument descriptor");
        let mut file = unsafe { std::fs::File::from_raw_fd(fd) };
        let mut magic = vec![0; MAGIC.len()];
        file.read_exact(&mut magic)?;
        ensure!(magic == MAGIC, "invalid expanded-argument snapshot");
        let mut data = Vec::new();
        file.read_to_end(&mut data)?;
        Ok(Arguments::from_expanded(arguments.program().map(ToOwned::to_owned), data)?)
    };
    use bald_error::ResultExt as _;
    let restored = restore().with_kind(bald_error_core::ErrorKind::InvalidInvocation)?;
    REPLAYED.store(true, Ordering::Relaxed);
    Ok(restored)
}

/// Whether a frontend handed this companion its link: it does so only for
/// actual LTO work.
pub fn replayed() -> bool {
    REPLAYED.load(Ordering::Relaxed)
}

fn companion_path() -> Result<std::path::PathBuf> {
    Ok(std::env::current_exe()?.with_file_name(COMPANION))
}

fn exec() -> Result<()> {
    let current = std::env::current_exe().context("locating linker executable")?;
    let host = current.with_file_name(COMPANION);
    ensure!(host != current, "plugin host must differ from the frontend");
    let arguments = ARGUMENTS.get().context("retaining original linker arguments")?;
    let snapshot = snapshot(arguments)?;
    let mut command = std::process::Command::new(&host);
    if let Some(request) = arguments.isolated() {
        request.send(&mut command);
    }
    command.arg(format!("{REPLAY_OPTION}{}", snapshot.as_raw_fd()));
    // Plugin hosts use mimalloc. Set the default before its constructors can
    // reserve arenas; setting it in main is too late for the first arena.
    // Commit arenas eagerly: on-demand commits cost parallel ThinLTO a
    // quarter of its time (64 modules at 16 threads: 0.31 -> 0.23 s, peak RSS
    // 292 -> 359 MB) and full LTO a tenth. Explicit user options take
    // priority. Preserve any spelling of the option and of its legacy name.
    if !["ARENA_EAGER_COMMIT", "EAGER_REGION_COMMIT"].into_iter().any(bald_env::mimalloc_set) {
        command.env("MIMALLOC_ARENA_EAGER_COMMIT", "2");
    }
    if let Some(program) = arguments.program() {
        command.arg0(program);
    }
    // Only this snapshot survives exec, and the companion closes it before
    // linking or forking. Large response files do not consume exec's ARG_MAX.
    fcntl(&snapshot, FcntlArg::F_SETFD(FdFlag::empty())).context("preparing expanded arguments for exec")?;
    // exec preserves the process group, inherited stdio and parent-death signal.
    // It also keeps the original PID when invoked from a Linux worker thread.
    // The fork completion pipe is close-on-exec: its parent falls back to
    // waitpid and receives this host's exit status after the output is ready.
    Err(command.exec()).with_context(|| {
        format!(
            "cannot execute plugin host {}; install it beside {}",
            host.display(),
            current.file_name().unwrap_or_default().to_string_lossy()
        )
    })
}

#[cfg(test)]
mod tests {
    use std::io::{Read as _, Write as _};
    use std::os::fd::{AsRawFd as _, IntoRawFd as _, OwnedFd};

    fn replay_owned(file: OwnedFd) -> bald_response::Arguments {
        let fd = file.as_raw_fd();
        assert!(fd >= 3);
        let command = format!("{}{fd}\0", super::REPLAY_OPTION).into_bytes();
        let args = bald_response::Arguments::from_expanded(Some("LiNk.ExE".into()), command).unwrap();
        let _ = file.into_raw_fd();
        // SAFETY: replay takes ownership of the descriptor just released by file.
        unsafe { super::replay(args) }.unwrap()
    }

    #[test]
    fn snapshot_replays_large_tokens_without_expanding_response_files_again() {
        let response = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(response.path(), "must-not-expand").unwrap();
        let tokens = [
            "".to_owned(),
            format!("@{}", response.path().display()),
            "literal 'quotes' \\\" and spaces".to_owned(),
            "x".repeat(3 << 20),
            "".to_owned(),
        ];
        let data: Vec<u8> = tokens.iter().flat_map(|s| s.bytes().chain([0])).collect();
        let arguments = bald_response::Arguments::from_expanded(Some("LiNk.ExE".into()), data).unwrap();
        let retained = super::retain(arguments);
        assert!(matches!(retained, super::Retained::Local(_)));
        let file = super::snapshot(retained.as_ref()).unwrap();
        use nix::fcntl::{FcntlArg, FdFlag, fcntl};
        assert_ne!(fcntl(&file, FcntlArg::F_GETFD).unwrap() & FdFlag::FD_CLOEXEC.bits(), 0);
        let restored = replay_owned(file.into());
        assert_eq!(restored.iter().collect::<Vec<_>>(), tokens);
        assert_eq!(restored.program(), Some(std::ffi::OsStr::new("LiNk.ExE")));
    }

    #[test]
    fn replay_closes_the_transferred_descriptor() {
        let (input, mut peer) = std::os::unix::net::UnixStream::pair().unwrap();
        peer.write_all(super::MAGIC).unwrap();
        peer.write_all(b"token\0").unwrap();
        peer.shutdown(std::net::Shutdown::Write).unwrap();
        let restored = replay_owned(input.into());
        assert_eq!(restored.iter().collect::<Vec<_>>(), ["token"]);
        // EOF proves replay closed its endpoint even if another thread has
        // reused the descriptor number. A leaked endpoint gives WouldBlock.
        peer.set_nonblocking(true).unwrap();
        assert_eq!(peer.read(&mut [0]).unwrap(), 0);
    }
}
