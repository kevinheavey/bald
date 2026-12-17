//! Bounded subprocess capture. Files avoid pipe deadlocks and do not require
//! extra drain threads. Linux pidfds avoid sleeping after small commands.
use anyhow::Result;
use std::io::{Read, Seek};
use std::process::{Child, Command, ExitStatus, Output};
use std::time::{Duration, Instant};
#[derive(Debug)]
pub struct Timeout;
impl std::fmt::Display for Timeout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("timed out")
    }
}
impl std::error::Error for Timeout {}
fn wait(child: &mut Child, timeout: Duration) -> std::io::Result<Option<ExitStatus>> {
    let start = Instant::now();
    #[cfg(target_os = "linux")]
    let pidfd = {
        use rustix::process::{Pid, PidfdFlags, pidfd_open};
        pidfd_open(Pid::from_child(child), PidfdFlags::empty()).ok()
    };
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Some(status));
        }
        let Some(left) = timeout.checked_sub(start.elapsed()) else { return Ok(None) };
        #[cfg(target_os = "linux")]
        if let Some(fd) = &pidfd {
            use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
            use std::os::fd::AsFd;
            let mut fds = [PollFd::new(fd.as_fd(), PollFlags::POLLIN)];
            let wait = PollTimeout::try_from(left.max(Duration::from_millis(1))).unwrap_or(PollTimeout::MAX);
            if poll(&mut fds, wait).is_ok() {
                continue;
            }
        }
        std::thread::sleep(left.min(Duration::from_millis(1)));
    }
}
thread_local! {
    /// The commands this thread ran since the last [`take_commands`], with
    /// their status: a finding's replay instructions.
    static COMMANDS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn take_commands() -> Vec<String> {
    COMMANDS.with(|commands| std::mem::take(&mut *commands.borrow_mut()))
}

fn note(cmd: &Command, outcome: &str) {
    COMMANDS.with(|commands| commands.borrow_mut().push(format!("{cmd:?}\n  # {outcome}")));
}

pub fn capture(cmd: &mut Command, timeout: Duration) -> Result<Output> {
    let result = capture_unlogged(cmd, timeout);
    match &result {
        Ok(output) => note(cmd, &output.status.to_string()),
        Err(error) => note(cmd, &format!("{error:#}")),
    }
    result
}

fn capture_unlogged(cmd: &mut Command, timeout: Duration) -> Result<Output> {
    let out = tempfile::tempfile()?;
    let err = tempfile::tempfile()?;
    cmd.stdout(out.try_clone()?).stderr(err.try_clone()?);
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(cmd, 0);
    let mut child = cmd.spawn()?;
    let status = match wait(&mut child, timeout) {
        Ok(Some(status)) => status,
        other => {
            #[cfg(unix)]
            {
                use rustix::process::{Pid, Signal, kill_process_group};
                // The unreaped child leads the process group we created.
                let _ = kill_process_group(Pid::from_child(&child), Signal::KILL);
            }
            let _ = child.kill();
            let _ = child.wait();
            other?;
            return Err(Timeout.into());
        }
    };
    fn read(mut file: std::fs::File) -> std::io::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        file.rewind()?;
        let len = file.metadata()?.len();
        file.take(len).read_to_end(&mut bytes)?;
        Ok(bytes)
    }
    Ok(Output { status, stdout: read(out)?, stderr: read(err)? })
}
