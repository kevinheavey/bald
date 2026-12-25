//! Wait for a child process rather than for the end of its output: a process
//! it leaves behind can hold its pipes open for as long as it lives.
use std::io::{self, Read as _, Seek as _};
use std::process::{Command, Output, Stdio};

/// [`Command::output`], but it returns when the program ends. The output goes
/// through files, so all the program itself wrote is in it.
pub fn output(command: &mut Command) -> io::Result<Output> {
    let (Ok(mut stdout), Ok(mut stderr)) = (tempfile::tempfile(), tempfile::tempfile()) else {
        return command.output();
    };
    let status =
        command.stdin(Stdio::null()).stdout(stdout.try_clone()?).stderr(stderr.try_clone()?).spawn()?.wait()?;
    let read = |file: &mut std::fs::File| {
        let mut bytes = Vec::new();
        file.rewind()?;
        file.read_to_end(&mut bytes)?;
        Ok::<_, io::Error>(bytes)
    };
    Ok(Output { status, stdout: read(&mut stdout)?, stderr: read(&mut stderr)? })
}

/// The end of a process, to wait for beside a pipe it writes to.
#[cfg(target_os = "linux")]
pub struct Exit(std::os::fd::OwnedFd);

#[cfg(target_os = "linux")]
impl Exit {
    /// Of an unreaped child. Linux before 5.3 has none.
    pub fn of(child: u32) -> Option<Self> {
        use rustix::process::{Pid, PidfdFlags, pidfd_open};
        let child = Pid::from_raw(child.try_into().ok()?)?;
        pidfd_open(child, PidfdFlags::empty()).ok().map(Self)
    }

    /// Block until `pipe` has something to read or has ended (true), or the
    /// process has ended and left nothing there to read (false).
    pub fn or_readable(&self, pipe: &impl std::os::fd::AsFd) -> io::Result<bool> {
        use rustix::event::{PollFd, PollFlags, Timespec, poll};
        let mut waited = [PollFd::new(pipe, PollFlags::IN), PollFd::new(&self.0, PollFlags::IN)];
        poll(&mut waited, None)?;
        if !waited[0].revents().is_empty() {
            return Ok(true);
        }
        // The process may have written after the pipe was looked at.
        Ok(poll(&mut waited[..1], Some(&Timespec { tv_sec: 0, tv_nsec: 0 }))? != 0)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::process::Command;

    fn end(process: &str) {
        assert!(Command::new("kill").arg(process.trim()).status().unwrap().success());
    }

    #[test]
    fn a_process_left_behind_does_not_hold_back_the_output() {
        let script = "sleep 600 & echo $!; echo error >&2; exit 3";
        let output = super::output(Command::new("sh").args(["-c", script])).unwrap();
        end(std::str::from_utf8(&output.stdout).unwrap());
        assert_eq!((output.status.code(), &output.stderr[..]), (Some(3), &b"error\n"[..]));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn what_an_ended_process_wrote_comes_before_its_end() {
        use std::io::BufRead as _;
        use std::process::Stdio;
        let script = "sleep 600 & echo $!; echo last";
        let mut child = Command::new("sh").args(["-c", script]).stdout(Stdio::piped()).spawn().unwrap();
        let exit = super::Exit::of(child.id()).unwrap();
        let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
        // Unreaped, so its end is seen while its output is still unread.
        std::thread::sleep(std::time::Duration::from_millis(100));
        let mut lines = String::new();
        while !stdout.buffer().is_empty() || exit.or_readable(stdout.get_ref()).unwrap() {
            stdout.read_line(&mut lines).unwrap();
        }
        let (process, rest) = lines.split_once('\n').unwrap();
        end(process);
        assert_eq!(rest, "last\n");
        child.wait().unwrap();
    }
}
