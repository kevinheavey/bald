use std::fs;
use std::path::Path;
use std::process::Command;
use std::thread::sleep;
use std::time::{Duration, Instant};

use bald_test_support_drivers::wait_child;

use super::{python, run, successful, workspace};

fn runner() -> Command {
    let mut command = python();
    command.arg(workspace().join("scripts/test-subreaper.py"));
    command
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn preserves_command_exit_status() {
    let output = run(runner().args(["/bin/sh", "-c", "exit 7"]));
    assert_eq!(output.status.code(), Some(7), "{output:?}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn reaps_an_orphaned_grandchild() {
    let temporary = tempfile::tempdir().unwrap();
    let marker = temporary.path().join("grandchild");
    successful(runner().args(["/bin/sh", "-c", "sleep 0.2 & printf '%s' \"$!\" > \"$MARKER\""]).env("MARKER", &marker));
    let pid: u32 = fs::read_to_string(marker).unwrap().parse().unwrap();
    assert!(pid > 0);
    assert!(!Path::new("/proc").join(pid.to_string()).exists(), "child {pid} still present");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn names_and_stops_an_orphan_that_does_not_end() {
    let output = run(runner().args(["/bin/sh", "-c", "sleep 3217 & exit 0"]).env("BALD_TEST_ORPHAN_SECONDS", "0.3"));
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let message = String::from_utf8_lossy(&output.stderr);
    assert!(message.contains("Still running 0.3 s after the tests ended:"), "{message}");
    let pid = message.lines().find_map(|line| line.trim().strip_suffix(": sleep 3217")).expect(&message);
    assert!(!Path::new("/proc").join(pid).exists(), "child {pid} still present");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn forwards_termination_to_a_running_command() {
    let temporary = tempfile::tempdir().unwrap();
    let marker = temporary.path().join("ready");
    let mut child =
        runner().args(["/bin/sh", "-c", ": > \"$MARKER\"; exec sleep 60"]).env("MARKER", &marker).spawn().unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    while !marker.exists() && Instant::now() < deadline {
        sleep(Duration::from_millis(10));
    }
    let started = marker.exists();
    use nix::sys::signal::{Signal, kill};
    let signal = kill(bald_test_support_drivers::child_pid(&child), Signal::SIGTERM);
    let status = wait_child(&mut child, Duration::from_secs(5));
    assert!(started, "command did not start");
    signal.unwrap();
    assert_eq!(status.and_then(|status| status.code()), Some(128 + libc::SIGTERM));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn forwards_cancellation_during_spawn() {
    let inject_signal_before_spawn = r#"
import os, signal, sys
from script_support import load_script
runner = load_script("test-subreaper.py")
original = runner.subprocess.Popen
def start(*args, **kwargs):
    os.kill(os.getpid(), signal.SIGTERM)
    return original(*args, **kwargs)
runner.subprocess.Popen = start
sys.exit(runner.run(["/bin/sh", "-c", "exec sleep 60"]))
"#;
    let result = run(python().args(["-c", inject_signal_before_spawn]));
    assert_eq!(result.status.code(), Some(128 + libc::SIGTERM), "{result:?}");
}
