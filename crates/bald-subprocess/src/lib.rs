//! Fork early-exit: the parent returns to the build system once the output
//! is written, while teardown (dropping data structures, unmapping inputs)
//! happens in an orphaned child nobody waits for, as in mold and wild.
//!
//! Must run before any threads are spawned (fork does not carry them).

#[cfg(unix)]
use bald_process_lifetime::unix::exit_now;

static EARLY_EXIT_PREFERRED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Mark this process's link as one whose teardown costs more than a fork:
/// an LTO host's address space is LLVM's, and unmapping it takes about ten
/// milliseconds even for small modules. Its frontend then releases early.
pub fn prefer_early_exit() {
    EARLY_EXIT_PREFERRED.store(true, std::sync::atomic::Ordering::Relaxed);
}

pub fn early_exit_preferred() -> bool {
    EARLY_EXIT_PREFERRED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Whether a link's teardown outweighs a fork: an LTO host's, or one with at
/// least 16 MiB of direct inputs, writing a file (not standard output).
/// Unmapping a multithreaded ripgrep Wasm link's memory cost it 5% at 16
/// threads; a fork costs a tiny link about as much, so small links keep
/// linking in one process.
pub fn early_exit_worth<'a>(output: &std::path::Path, inputs: impl IntoIterator<Item = &'a std::path::Path>) -> bool {
    let large = || {
        let mut sizes = inputs.into_iter().map(|path| std::fs::metadata(path).map_or(0, |metadata| metadata.len()));
        sizes
            .try_fold(
                0u64,
                |total, bytes| if total.saturating_add(bytes) >= 16 << 20 { Err(()) } else { Ok(total + bytes) },
            )
            .is_err()
    };
    output.as_os_str() != "-" && (early_exit_preferred() || large())
}

/// The right to release the waiting parent. Only the child receives one.
/// Dropping the Unix writer without notifying makes the parent wait for
/// the actual exit status. The token cannot be copied or used twice.
pub struct Completion(#[cfg(unix)] std::io::PipeWriter, #[cfg(windows)] windows::NotifyPipe);

/// After the link process `child` died to a signal: remove the output it was
/// writing at its working file, and put back a previous output it was
/// moving aside (see `bald_output_stage`). The final path never held a
/// torn file, so the build sees the old output or none and reruns the link.
#[cfg(unix)]
fn discard_partial_output(path: &std::path::Path, child: libc::pid_t) {
    if let Ok(child) = u32::try_from(child) {
        bald_output_stage::clear_leftovers(path, child);
    }
}

/// The signal that interrupted the waiting parent, or zero.
#[cfg(unix)]
static INTERRUPTED: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

/// Whether this process has threads besides the calling one, as the
/// kernel's task information tells on macOS.
#[cfg(target_vendor = "apple")]
fn other_threads() -> bool {
    // SAFETY: an all-zero proc_taskinfo is a valid value of the plain C struct.
    let mut info: libc::proc_taskinfo = unsafe { std::mem::zeroed() };
    let size = std::mem::size_of::<libc::proc_taskinfo>() as libc::c_int;
    // SAFETY: the buffer is a proc_taskinfo of the size passed.
    let read = unsafe {
        libc::proc_pidinfo(nix::unistd::getpid().as_raw(), libc::PROC_PIDTASKINFO, 0, (&raw mut info).cast(), size)
    };
    read == size && info.pti_threadnum > 1
}

/// Whether this process has threads besides the calling one, as Linux's
/// `/proc/self/stat` tells (a system without it is taken to have none).
#[cfg(all(unix, not(target_vendor = "apple")))]
fn other_threads() -> bool {
    use std::io::Read as _;
    let mut buffer = [0u8; 1024];
    let Ok(read) = std::fs::File::open("/proc/self/stat").and_then(|mut file| file.read(&mut buffer)) else {
        return false;
    };
    threads_in(&buffer[..read]).is_some_and(|threads| threads > 1)
}

/// The thread count of a `/proc/<pid>/stat` line: its 20th field. The
/// command name, in parentheses, may hold spaces and parentheses itself,
/// so the fields are counted from its last `)`.
#[cfg(all(unix, not(target_vendor = "apple")))]
fn threads_in(stat: &[u8]) -> Option<u32> {
    let fields = &stat[stat.iter().rposition(|&byte| byte == b')')? + 1..];
    let threads = fields.split(|&byte| byte == b' ').filter(|field| !field.is_empty()).nth(17)?;
    std::str::from_utf8(threads).ok()?.parse().ok()
}

#[cfg(unix)]
extern "C" fn on_interrupt(signal: libc::c_int) {
    INTERRUPTED.store(signal, std::sync::atomic::Ordering::Relaxed);
}

/// Fork. In the parent: block until the child signals success (then exit 0)
/// or dies (then propagate its exit code). The child receives a token to
/// pass to [`notify_parent`] once the output file is complete.
///
/// A child that dies to a signal leaves no rollback behind it, so the parent
/// cleans up `output`; the same when the parent itself is interrupted (make
/// or ninja forwarding Ctrl-C), after it has killed the child.
///
/// Windows has no fork, so there this keeps the link in this process; a
/// native link uses [`early_exit`] instead.
pub fn fork_early_exit(output: &std::path::Path) -> Option<Completion> {
    fork_early_exit_closing(output, &mut None)
}

/// [`fork_early_exit`], after which the parent closes `child_only` (a lock
/// the child now holds alone): a child that execs a plugin host loses its
/// copy, and the host must be able to take the lock again while the parent
/// waits.
#[cfg(unix)]
pub fn fork_early_exit_closing(output: &std::path::Path, child_only: &mut Option<std::fs::File>) -> Option<Completion> {
    #[cfg(target_os = "linux")]
    use nix::sys::signal::Signal;
    use rustix::process::Pid;
    // The child has only the forking thread: a lock another one held (a
    // thread pool starting, an allocator) would stay held there, and the
    // link would wait on it for ever. Such a process links in place.
    if other_threads() {
        return None;
    }
    // The pipe is close-on-exec so a plugin host cannot keep the parent waiting.
    let (reader, writer) = std::io::pipe().ok()?;
    // Read before forking. A parent killed before the child's getppid
    // would otherwise be mistaken for the reaper.
    #[cfg(target_os = "linux")]
    let parent = nix::unistd::getpid();
    // SAFETY: the one-shot CLI forks before spawning any threads or
    // loading plugins and has checked for other threads above.
    let forked = unsafe { bald_process_lifetime::unix::fork_reapable() }?;
    if let nix::unistd::ForkResult::Parent { child } = forked {
        let child = Pid::from_raw(child.as_raw())?;
        drop(writer);
        drop(child_only.take());
        wait_for_output(output, child, reader);
    }

    // The link must not outlive a parent killed before publication.
    // notify_parent lifts this before releasing the parent.
    #[cfg(target_os = "linux")]
    {
        let _ = nix::sys::prctl::set_pdeathsig(Signal::SIGKILL);
        if nix::unistd::getppid() != parent {
            exit_now(1);
        }
    }
    drop(reader);
    Some(Completion(writer))
}

#[cfg(unix)]
fn wait_for_output(output: &std::path::Path, child: rustix::process::Pid, reader: std::io::PipeReader) -> ! {
    use nix::errno::Errno;
    use nix::sys::signal::{SaFlags, SigAction, SigHandler, SigSet, Signal, sigaction};
    use std::sync::atomic::Ordering::Relaxed;

    // No SA_RESTART. The handler must interrupt the blocking pipe read.
    let action = SigAction::new(SigHandler::Handler(on_interrupt), SaFlags::empty(), SigSet::empty());
    for signal in [Signal::SIGINT, Signal::SIGTERM, Signal::SIGHUP] {
        // SAFETY: the handler only stores to a static lock-free atomic.
        let _ = unsafe { sigaction(signal, &action) };
    }
    #[cfg(all(target_os = "linux", target_pointer_width = "64"))]
    release::release_file_pages();
    // Another process may hold the pipe's writer open after the child ended:
    // the LTO worker is forked from it, and a plugin can fork in turn.
    #[cfg(target_os = "linux")]
    let exit = bald_process_lifetime::child::Exit::of(child.as_raw_pid().unsigned_abs());
    let mut buf = [0u8; 1];
    while INTERRUPTED.load(Relaxed) == 0 {
        #[cfg(target_os = "linux")]
        if let Some(exit) = &exit {
            match exit.or_readable(&reader) {
                Ok(false) => break,
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                Ok(true) | Err(_) => {}
            }
        }
        match nix::unistd::read(&reader, &mut buf) {
            Ok(1) => exit_now(0),
            Err(Errno::EINTR) => continue,
            _ => break,
        }
    }
    let status = reap(child);
    let interrupted = INTERRUPTED.load(Relaxed);
    if interrupted != 0 {
        discard_partial_output(output, child.as_raw_pid());
        bald_process_lifetime::unix::reraise(interrupted);
        exit_now(128 + interrupted);
    }
    // An unavailable wait status must never report a successful link.
    let Ok(status) = status else { exit_now(1) };
    if let Some(code) = status.exit_status() {
        exit_now(code);
    }
    // SIGBUS on a full filesystem, the OOM killer, or another fatal signal.
    discard_partial_output(output, child.as_raw_pid());
    let Some(signal) = status.terminating_signal() else { exit_now(1) };
    let message = format!("bald: link process killed by signal {signal}\n");
    let _ = rustix::io::write(rustix::stdio::stderr(), message.as_bytes());
    exit_now(128 + signal);
}

#[cfg(unix)]
fn reap(child: rustix::process::Pid) -> rustix::io::Result<rustix::process::WaitStatus> {
    use rustix::io::{Errno, retry_on_intr};
    use rustix::process::{Signal, WaitOptions, kill_process, waitpid};
    use std::sync::atomic::Ordering::Relaxed;

    // Dropping the writer can precede the child's exit. Cancellation must
    // still interrupt that wait. Never signal a PID after it was reaped.
    while INTERRUPTED.load(Relaxed) == 0 {
        match waitpid(Some(child), WaitOptions::empty()) {
            Ok(Some((_, status))) => return Ok(status),
            Ok(None) | Err(Errno::INTR) => {}
            Err(error) => return Err(error),
        }
    }
    // Let the child clean up its side outputs, then insist.
    let _ = kill_process(child, Signal::TERM);
    for _ in 0..200 {
        if let Some((_, status)) = retry_on_intr(|| waitpid(Some(child), WaitOptions::NOHANG))? {
            return Ok(status);
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    let _ = kill_process(child, Signal::KILL);
    retry_on_intr(|| waitpid(Some(child), WaitOptions::empty()))?.map(|(_, status)| status).ok_or(Errno::CHILD)
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
mod release;
#[cfg(windows)]
mod windows;

/// Windows has no fork: the link stays in this process.
#[cfg(windows)]
#[inline]
pub fn fork_early_exit_closing(
    _output: &std::path::Path,
    _child_only: &mut Option<std::fs::File>,
) -> Option<Completion> {
    None
}

/// A native link's early exit: [`fork_early_exit`] on Unix. Windows runs
/// the command again as a worker the first process waits for (see
/// `windows`), only when `worth` it: starting one costs about 4 ms, and
/// only large links' teardown repays it. A worker always knows itself.
pub fn early_exit(output: &std::path::Path, worth: bool) -> Option<Completion> {
    #[cfg(windows)]
    return windows::early_exit(output, worth).map(Completion);
    #[cfg(unix)]
    {
        let _ = worth;
        fork_early_exit(output)
    }
}

/// Signal the waiting parent that the output file is complete.
#[cfg(unix)]
pub fn notify_parent(Completion(mut writer): Completion) -> std::io::Result<()> {
    // A caller that captures linker output waits for EOF on these pipes as
    // well as for the parent PID, so the teardown child must not hold them.
    // Flush first so -M and other successful-link output is complete.
    use std::io::Write as _;

    std::io::stdout().flush()?;
    std::io::stderr().flush()?;
    // The parent exits on the success byte. Teardown must outlive it.
    #[cfg(target_os = "linux")]
    let _ = nix::sys::prctl::set_pdeathsig(None);
    bald_process_lifetime::unix::outlive_link();
    writer.write_all(&[1])?;
    drop(writer);
    // Let the parent exit before teardown takes this CPU. With one CPU the
    // woken parent waited behind the teardown: tiny links took 7-12% longer
    // than with --no-fork (Ryzen 7950X3D, one allowed CPU), and now take
    // as long. Four CPUs: 3-4% faster; beside a busy loop per CPU, unchanged.
    #[cfg(target_os = "linux")]
    let _ = nix::sched::sched_yield();
    // What is left (the incremental state, the cache) is for a later link,
    // and the next command (a test run, another link) starts now: let it
    // have the cores first. macOS applies a process's nice value to every
    // thread, the link's pool included. A rust-analyzer link after it went
    // 26 to 19 ms slower than alone; under a busy build the teardown takes
    // 1.6 s rather than 0.9.
    #[cfg(target_vendor = "apple")]
    let _ = rustix::process::setpriority_process(None, 10);
    // Point stdout and stderr at /dev/null rather than closing them: a closed
    // descriptor 1 or 2 is reused by the next file opened (the link cache),
    // and any later print or panic message would then land in that file.
    redirect_stdio();
    Ok(())
}

#[cfg(unix)]
fn redirect_stdio() {
    use nix::fcntl::{OFlag, open};
    use nix::sys::stat::Mode;
    use nix::unistd::{close, dup2_stderr, dup2_stdout};
    use std::os::fd::{AsRawFd, IntoRawFd};

    let null = open(c"/dev/null", OFlag::O_RDWR | OFlag::O_CLOEXEC, Mode::empty()).ok();
    if !null.as_ref().is_some_and(|fd| dup2_stdout(fd).is_ok()) {
        let _ = close(libc::STDOUT_FILENO);
    }
    if !null.as_ref().is_some_and(|fd| dup2_stderr(fd).is_ok()) {
        let _ = close(libc::STDERR_FILENO);
    }
    if let Some(fd) = null
        && fd.as_raw_fd() <= libc::STDERR_FILENO
    {
        // open filled a closed standard slot. Keep that slot open too.
        let _ = fd.into_raw_fd();
    }
}

#[cfg(windows)]
pub fn notify_parent(Completion(handle): Completion) -> std::io::Result<()> {
    windows::notify(handle)
}

#[cfg(all(test, unix))]
mod tests {
    // A forking link's own test is `tests/fork.rs`: a test harness has threads.
    #[cfg(not(target_vendor = "apple"))]
    #[test]
    fn the_thread_count_is_read_past_any_parenthesis_in_the_command_name() {
        let line = |name: &str, threads: u32| {
            format!("4242 ({name}) S 1 4242 4242 0 -1 4194560 100 0 0 0 1 2 0 0 20 0 {threads} 0 77 1000 200\n")
        };
        assert_eq!(super::threads_in(line("bald", 1).as_bytes()), Some(1));
        assert_eq!(super::threads_in(line("a) b (c) 9 9", 33).as_bytes()), Some(33));
        assert_eq!(super::threads_in(b"4242 (bald) S 1"), None);
        assert_eq!(super::threads_in(b"no name"), None);
    }

    #[test]
    fn another_thread_is_seen() {
        let (stop, wait) = std::sync::mpsc::channel::<()>();
        let other = std::thread::spawn(move || wait.recv());
        assert!(super::other_threads());
        drop(stop);
        let _ = other.join();
    }
}
