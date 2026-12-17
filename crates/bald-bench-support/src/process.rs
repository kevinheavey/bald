//! Release a prepared child immediately before exec, stop when its exit event
//! is observed, then reap and drain outside timing. This is not spawn timing.

use anyhow::{Context, Result, ensure};
use nix::{
    errno::Errno,
    poll::{PollFd, PollFlags, poll},
    unistd::{pipe, read, write},
};
use rustix::io::retry_on_intr;
use rustix::process::{
    Pid, Signal, WaitOptions, WaitStatus, kill_process, kill_process_group, test_kill_process_group, waitpgid, waitpid,
};
use std::{
    collections::BTreeMap,
    ffi::{CString, OsString},
    fs::File,
    io::{Read, Seek, SeekFrom},
    os::{
        fd::{AsFd, OwnedFd},
        unix::ffi::OsStrExt,
    },
    path::Path,
    sync::atomic::{AtomicBool, Ordering},
    time::{Duration, Instant},
};

static INTERRUPTED: AtomicBool = AtomicBool::new(false);
extern "C" fn interrupt(_: i32) {
    INTERRUPTED.store(true, Ordering::Relaxed);
}

pub fn install_signals() -> Result<()> {
    use nix::sys::signal::{SaFlags, SigAction, SigHandler, SigSet, Signal, sigaction};
    let action = SigAction::new(SigHandler::Handler(interrupt), SaFlags::empty(), SigSet::empty());
    for signal in [Signal::SIGINT, Signal::SIGTERM] {
        // SAFETY: the handler only performs an atomic store. Child exec
        // resets caught signals.
        unsafe { sigaction(signal, &action) }.context("install signal handler")?;
    }
    Ok(())
}

pub fn check_interrupted() -> Result<()> {
    ensure!(!INTERRUPTED.load(Ordering::Relaxed), "benchmark interrupted");
    Ok(())
}

fn readable(fd: &OwnedFd, deadline: Instant) -> Result<bool> {
    let mut fds = [PollFd::new(fd.as_fd(), PollFlags::POLLIN)];
    loop {
        check_interrupted()?;
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Ok(false);
        }
        match poll(&mut fds, left.as_millis().clamp(1, 100) as u16) {
            Ok(0) | Err(Errno::EINTR) => continue,
            Ok(_) => return Ok(true),
            Err(error) => return Err(std::io::Error::from(error)).context("poll"),
        }
    }
}

#[cfg(target_os = "linux")]
fn exit_event(pid: Pid) -> Result<OwnedFd> {
    use rustix::process::{PidfdFlags, pidfd_open};
    pidfd_open(pid, PidfdFlags::empty()).context("process exit event unavailable")
}

#[cfg(target_os = "macos")]
fn exit_event(pid: Pid) -> Result<OwnedFd> {
    use nix::sys::event::{EvFlags, EventFilter, FilterFlag, KEvent, Kqueue};
    let queue = Kqueue::new().context("process exit event unavailable")?;
    let change = KEvent::new(
        pid.as_raw_pid() as usize,
        EventFilter::EVFILT_PROC,
        EvFlags::EV_ADD | EvFlags::EV_ONESHOT,
        FilterFlag::NOTE_EXIT,
        0,
        0,
    );
    queue.kevent(&[change], &mut [], None).context("register process exit event")?;
    Ok(queue.into())
}

fn reap(pid: Pid) -> Result<Option<WaitStatus>> {
    #[cfg(test)]
    tests::REAP_DELAY.with(|delay| {
        let delay = delay.replace(Duration::ZERO);
        if !delay.is_zero() {
            std::thread::sleep(delay);
        }
    });
    match retry_on_intr(|| waitpid(Some(pid), WaitOptions::empty())) {
        Ok(result) => Ok(result.map(|(_, status)| status)),
        Err(rustix::io::Errno::CHILD) => Ok(None),
        Err(error) => Err(error.into()),
    }
}

fn drain(pid: Pid, timeout: Duration) -> Result<()> {
    let deadline = Instant::now() + timeout;
    loop {
        loop {
            match retry_on_intr(|| waitpgid(pid, WaitOptions::NOHANG)) {
                Ok(Some(_)) => continue,
                Ok(None) | Err(rustix::io::Errno::CHILD) => break,
                Err(error) => return Err(error.into()),
            }
        }
        if let Err(error) = test_kill_process_group(pid) {
            if error == rustix::io::Errno::SRCH {
                return Ok(());
            }
            // macOS reports a group whose last members are exiting
            // orphans, not yet reaped by launchd, as not ours to signal.
            // They are gone once it reaps them; wait for that.
            ensure!(cfg!(target_os = "macos") && error == rustix::io::Errno::PERM, "cannot verify descendant exit");
        }
        ensure!(Instant::now() < deadline, "descendants did not drain");
        check_interrupted()?;
        std::thread::sleep(Duration::from_micros(500));
    }
}

struct Child {
    pid: Option<Pid>,
    reaped: bool,
}
impl Drop for Child {
    fn drop(&mut self) {
        if let Some(pid) = self.pid {
            // Only this launch's process group. Also kill the PID if setup failed
            // before setpgid. Reap while still owning the PID, before it can reuse.
            let _ = kill_process_group(pid, Signal::KILL);
            if !self.reaped {
                let _ = kill_process(pid, Signal::KILL);
                let _ = reap(pid);
            }
            let _ = drain(pid, Duration::from_secs(2));
        }
    }
}

pub fn run(
    command: &[String],
    cwd: &Path,
    env: &BTreeMap<OsString, OsString>,
    timeout: Duration,
) -> Result<(f64, i32, String)> {
    check_interrupted()?;
    ensure!(!command.is_empty() && Path::new(&command[0]).is_absolute(), "executable must be absolute");
    let argv: Vec<CString> =
        command.iter().map(|s| CString::new(s.as_bytes())).collect::<std::result::Result<_, _>>()?;
    let mut args: Vec<_> = argv.iter().map(|s| s.as_ptr()).collect();
    args.push(std::ptr::null());
    let env: Vec<CString> = env
        .iter()
        .map(|(k, v)| {
            let mut pair = k.as_bytes().to_vec();
            pair.push(b'=');
            pair.extend(v.as_bytes());
            CString::new(pair)
        })
        .collect::<std::result::Result<_, _>>()?;
    let mut envp: Vec<_> = env.iter().map(|s| s.as_ptr()).collect();
    envp.push(std::ptr::null());
    let cwd = CString::new(cwd.as_os_str().as_bytes())?;
    let (ready_r, ready_w) = pipe().context("pipe")?;
    let (go_r, go_w) = pipe().context("pipe")?;
    let null = File::options().write(true).open("/dev/null")?;
    let mut errors = tempfile::tempfile()?;
    #[cfg(target_os = "linux")]
    nix::sys::prctl::set_child_subreaper(true).context("enable descendant reaping")?;
    // SAFETY: the child only uses async-signal-safe operations with
    // prebuilt arguments before execve or _exit. No allocation or unwind.
    let pid = unsafe { libc::fork() };
    ensure!(pid >= 0, "fork: {}", std::io::Error::last_os_error());
    let Some(pid) = Pid::from_raw(pid) else {
        use nix::unistd::{Pid, chdir, close, dup2_stderr, dup2_stdout, setpgid};
        let _ = close(ready_r);
        let _ = close(go_w);
        let this = Pid::from_raw(0);
        // Passing a CStr keeps chdir allocation-free. The exec wrapper
        // would allocate new pointer arrays, so use the prepared ones.
        if setpgid(this, this).is_err()
            || chdir(cwd.as_c_str()).is_err()
            || dup2_stdout(&null).is_err()
            || dup2_stderr(&errors).is_err()
            || write(&ready_w, b"R") != Ok(1)
        {
            // SAFETY: skip Rust cleanup and inherited exit handlers.
            unsafe { libc::_exit(126) };
        }
        let _ = close(ready_w);
        let mut go = [0];
        if read(&go_r, &mut go) != Ok(1) || go != *b"G" {
            // SAFETY: no Rust cleanup in the forked child.
            unsafe { libc::_exit(126) };
        }
        let _ = close(go_r);
        // SAFETY: both pointer arrays are null-terminated and borrow live
        // C strings. An exec error must also skip inherited exit handlers.
        unsafe {
            libc::execve(argv[0].as_ptr(), args.as_ptr(), envp.as_ptr());
            libc::_exit(127);
        }
    };
    let mut child = Child { pid: Some(pid), reaped: false };
    drop(ready_w);
    drop(go_r);
    ensure!(readable(&ready_r, Instant::now() + timeout)?, "launcher setup timed out");
    let mut ready = [0];
    ensure!(read(&ready_r, &mut ready) == Ok(1) && ready == *b"R", "launcher setup failed");
    let event = exit_event(pid)?;
    let started = Instant::now();
    ensure!(write(&go_w, b"G") == Ok(1), "release child");
    ensure!(readable(&event, started + timeout)?, "command timed out");
    // Status collection is not command execution. In particular, a delayed
    // reap must not inflate the measured interval after observing exit.
    let elapsed = started.elapsed().as_secs_f64() * 1000.0;
    let status = reap(pid)?;
    child.reaped = true;
    let status = status.context("child exit status was unavailable")?;
    drain(pid, Duration::from_secs(30)).context("post-parent-exit drain")?;
    child.pid = None;
    let code =
        status.exit_status().or_else(|| status.terminating_signal().map(|sig| -sig)).context("child did not exit")?;
    let size = errors.metadata()?.len();
    errors.seek(SeekFrom::Start(size.saturating_sub(4096)))?;
    let mut tail = Vec::new();
    errors.read_to_end(&mut tail)?;
    Ok((elapsed, code, String::from_utf8_lossy(&tail).into_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    std::thread_local! {
        pub(super) static REAP_DELAY: std::cell::Cell<Duration> =
            const { std::cell::Cell::new(Duration::ZERO) };
    }

    fn shell(script: &str, seconds: f64) -> Result<(f64, i32, String)> {
        run(
            &["/bin/sh".into(), "-c".into(), script.into()],
            Path::new("/"),
            &std::env::vars_os().collect(),
            Duration::from_secs_f64(seconds),
        )
    }

    #[test]
    fn captures_status_stderr_and_exec_failure() {
        let (ms, code, diagnostic) = shell("echo diagnostic >&2; exit 7", 5.0).unwrap();
        assert!(ms > 0.0);
        assert_eq!(code, 7);
        assert!(diagnostic.contains("diagnostic"));
        let (_, code, _) =
            run(&["/no-such-bald-bench-program".into()], Path::new("/"), &BTreeMap::new(), Duration::from_secs(5))
                .unwrap();
        assert_eq!(code, 127);
    }

    #[test]
    fn signal_death_reports_the_negative_signal_number() {
        let (_, code, _) = shell("kill -TERM $$", 5.0).unwrap();
        assert_eq!(code, -libc::SIGTERM);
    }

    #[test]
    fn reaping_is_outside_timing() {
        REAP_DELAY.with(|delay| delay.set(Duration::from_millis(200)));
        let start = Instant::now();
        let (ms, code, _) = shell("exit 0", 5.0).unwrap();
        assert_eq!(code, 0);
        assert!(start.elapsed().as_secs_f64() * 1000.0 - ms > 150.0);
    }

    #[test]
    fn descendants_drain_outside_timing() {
        let start = Instant::now();
        let (ms, code, _) = shell("sleep 0.2 & exit 0", 5.0).unwrap();
        assert_eq!(code, 0);
        assert!(start.elapsed().as_secs_f64() * 1000.0 - ms > 100.0);
    }

    #[test]
    fn timeout_kills_and_reaps_the_launched_group() {
        let directory = tempfile::tempdir().unwrap();
        let pid_file = directory.path().join("pid");
        let script = format!("echo $$ > {}; sleep 20", pid_file.display());
        let error = shell(&script, 0.1).unwrap_err();
        assert!(error.to_string().contains("timed out"));
        let pid: i32 = std::fs::read_to_string(pid_file).unwrap().trim().parse().unwrap();
        assert_eq!(test_kill_process_group(Pid::from_raw(pid).unwrap()), Err(rustix::io::Errno::SRCH));
    }
}
