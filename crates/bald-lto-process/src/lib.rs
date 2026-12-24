//! Prestart a plugin host before threads; late discoveries use a fresh exec.
#![cfg(unix)]
pub mod session;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub mod thinlto;

use anyhow::{Context, Result};
use rustix::io::{Errno, retry_on_intr};
use rustix::process::{Pid, Signal, WaitOptions, kill_process, waitpid};
#[cfg(target_os = "linux")]
use std::os::unix::process::CommandExt;
use std::{
    fs::File,
    io,
    os::{
        fd::OwnedFd,
        unix::{net::UnixStream, process::ExitStatusExt},
    },
    process::{Child, Command, ExitStatus, Stdio},
};

static EARLY: bald_par::Mutex<Option<(Process, File)>> = bald_par::Mutex::new(None);
enum Kind {
    Fork(Pid),
    Exec(Child),
}
pub struct Process(Option<Kind>);
impl Process {
    pub fn kill(&mut self) -> io::Result<()> {
        match self.0.as_mut().ok_or_else(|| io::Error::other("LTO worker was already reaped"))? {
            Kind::Exec(child) => child.kill(),
            Kind::Fork(pid) => kill_process(*pid, Signal::KILL).map_err(io::Error::from),
        }
    }
    pub fn wait(&mut self) -> io::Result<ExitStatus> {
        let result = match self.0.as_mut().ok_or_else(|| io::Error::other("LTO worker was already reaped"))? {
            Kind::Exec(child) => child.wait(),
            // Preserve the entire wait word, including core dumps and
            // real-time signal numbers outside the portable signal enum.
            Kind::Fork(pid) => retry_on_intr(|| waitpid(Some(*pid), WaitOptions::empty()))
                .and_then(|result| result.ok_or(Errno::CHILD))
                .map(|(_, status)| ExitStatus::from_raw(status.as_raw()))
                .map_err(io::Error::from),
        };
        if result.is_ok() || result.as_ref().is_err_and(|error| error.raw_os_error() == Some(libc::ECHILD)) {
            self.0 = None;
        }
        result
    }
}
impl Drop for Process {
    fn drop(&mut self) {
        if self.0.is_some() {
            let _ = self.kill();
            let _ = self.wait();
        }
    }
}
fn channel() -> io::Result<(File, File)> {
    let (parent, worker) = UnixStream::pair()?;
    Ok((File::from(OwnedFd::from(parent)), File::from(OwnedFd::from(worker))))
}

/// Own an unused prestarted worker until link setup either consumes or cancels it.
pub struct Prepared;
impl Drop for Prepared {
    fn drop(&mut self) {
        if let Some((mut child, io)) = EARLY.with(Option::take) {
            let _ = child.kill();
            drop(io);
            let _ = child.wait();
        }
    }
}

/// Prepare at the CLI's existing pre-thread fork boundary. Failure falls back
/// to exec when a plugin is actually needed; non-LTO links create no worker.
///
/// # Safety
/// The caller must own a one-shot process with no other threads or loaded
/// plugins. It must retain the guard until that link completes, and call this
/// at most once. Inherited atfork/exit handlers must be safe in that process.
pub unsafe fn prepare(worker: fn(File) -> Result<()>) -> Option<Prepared> {
    let (parent, child) = channel().ok()?;
    // SAFETY: the caller owns the one-shot CLI before worker threads or plugins start.
    let forked = unsafe { bald_process_lifetime::unix::fork_reapable() }?;
    let nix::unistd::ForkResult::Parent { child: pid } = forked else {
        drop(parent);
        // The link held glibc to one arena for its own workers; LLVM's
        // threads allocate through malloc concurrently.
        bald_alloc_pages::system_heap::restore_native_arenas();
        let code = match worker(child) {
            Ok(()) => 0,
            Err(error) => {
                eprintln!("bald: LTO session: {error:#}");
                1
            }
        };
        std::process::exit(code);
    };
    drop(child);
    let early = (Process(Some(Kind::Fork(Pid::from_raw(pid.as_raw())?))), parent);
    EARLY.with(|slot| *slot = Some(early));
    Some(Prepared)
}

pub fn spawn(argument: &str) -> Result<(Process, File)> {
    if let Some(early) = EARLY.with(Option::take) {
        return Ok(early);
    }
    let (parent, worker) = channel()?;
    let mut command = Command::new(std::env::current_exe()?);
    command.arg(argument).env_remove("BALD_INTERNAL_VERIFY_OUTPUT").stdin(Stdio::from(worker));
    // The session's code generation runs on the CPUs bald was given, not on
    // its own narrowed placement (affinity survives exec, and LLVM sizes its
    // backend pool from it).
    #[cfg(target_os = "linux")]
    if let Some(cpus) = bald_pool_topology::inherited_cpus() {
        use nix::sched::{CpuSet, sched_setaffinity};
        let mut mask = CpuSet::new();
        for &cpu in cpus {
            let _ = mask.set(cpu);
        }
        // SAFETY: the hook only calls sched_setaffinity, async-signal-safe,
        // on a mask built before fork.
        unsafe {
            command.pre_exec(move || {
                let _ = sched_setaffinity(nix::unistd::Pid::from_raw(0), &mask);
                Ok(())
            });
        }
    }
    let child = command.spawn().context("starting isolated LTO session")?;
    Ok((Process(Some(Kind::Exec(child))), parent))
}

#[cfg(test)]
mod tests {
    use super::{Kind, Pid, Process};
    use std::os::unix::process::ExitStatusExt;
    use std::process::Command;

    #[expect(clippy::zombie_processes, reason = "Process takes over reaping the test child by PID")]
    fn worker(script: &str) -> Process {
        let child = Command::new("sh").args(["-c", script]).spawn().unwrap();
        // Give the same wait path as a prestarted worker sole ownership
        // of reaping this child, without forking the test harness.
        Process(Some(Kind::Fork(Pid::from_child(&child))))
    }

    #[test]
    fn wait_consumes_the_process_and_keeps_the_exit_code() {
        let mut process = worker("exit 17");
        assert_eq!(process.wait().unwrap().code(), Some(17));
        assert!(process.wait().is_err());
        assert!(process.kill().is_err());
    }

    #[test]
    fn wait_preserves_signal_death() {
        let mut process = worker("exec sleep 60");
        process.kill().unwrap();
        assert_eq!(process.wait().unwrap().signal(), Some(libc::SIGKILL));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn wait_preserves_realtime_signals() {
        let signal = libc::SIGRTMAX();
        let mut process = worker(&format!("kill -{signal} $$"));
        assert_eq!(process.wait().unwrap().signal(), Some(signal));
    }
}
