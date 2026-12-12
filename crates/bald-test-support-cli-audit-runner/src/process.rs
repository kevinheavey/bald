//! One command with a timeout, its output captured.

use std::ffi::OsString;
use std::io::Read;
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::mpsc::{Sender, channel};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use crate::Exit;

fn drain(mut pipe: impl Read + Send + 'static, done: Sender<()>) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut data = Vec::new();
        let _ = pipe.read_to_end(&mut data);
        let _ = done.send(());
        data
    })
}

fn code(status: ExitStatus) -> i32 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return -signal;
        }
    }
    status.code().unwrap_or(-1)
}

/// Run `command` in `cwd` with exactly `environment`, killing it after
/// `timeout`. Standard input is empty.
pub(crate) fn run(
    command: &[OsString],
    cwd: &Path,
    environment: &[(OsString, OsString)],
    timeout: Duration,
) -> (Exit, Vec<u8>, Vec<u8>) {
    let deadline = Instant::now() + timeout;
    let spawned = Command::new(&command[0])
        .args(&command[1..])
        .current_dir(cwd)
        .env_clear()
        .envs(environment.iter().map(|(key, value)| (key, value)))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match spawned {
        Ok(child) => child,
        Err(error) => panic!("cannot run {}: {error}", Path::new(&command[0]).display()),
    };
    let (done, finished) = channel();
    let (Some(stdout), Some(stderr)) = (child.stdout.take(), child.stderr.take()) else {
        unreachable!("both streams are piped");
    };
    let readers = [drain(stdout, done.clone()), drain(stderr, done)];
    let mut timed_out = false;
    for _ in 0..2 {
        if finished.recv_timeout(deadline.saturating_duration_since(Instant::now())).is_err() {
            timed_out = true;
            break;
        }
    }
    if timed_out {
        let _ = child.kill();
    }
    let [stdout, stderr] = readers.map(|reader| reader.join().unwrap_or_default());
    let exit = loop {
        if timed_out {
            let _ = child.wait();
            break Exit::Timeout;
        }
        match child.try_wait() {
            Ok(Some(status)) => break Exit::Code(code(status)),
            Ok(None) if Instant::now() < deadline => std::thread::sleep(Duration::from_micros(100)),
            Ok(None) | Err(_) => {
                let _ = child.kill();
                timed_out = true;
            }
        }
    };
    (exit, stdout, stderr)
}
