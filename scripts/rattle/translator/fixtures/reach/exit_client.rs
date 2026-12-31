// Linux child modes from crates/bald-subprocess/tests/fork.rs. The audit
// launches each with a private working directory and inherited descriptors.
use bald_process_lifetime::unix::{exit_now, reraise};
use bald_subprocess::{fork_early_exit, fork_early_exit_closing, notify_parent};
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::FromRawFd;

fn inherited(arg: String) -> File {
    let fd = arg.parse::<i32>().unwrap();
    assert!(fd > 2);
    // SAFETY: The launcher passes a distinct open descriptor for each input.
    // Only this call takes ownership of it.
    unsafe { File::from_raw_fd(fd) }
}

fn checkpoint(control: &mut File, stage: u8) {
    control.write_all(&[stage]).unwrap();
    let mut reply = [0u8; 1];
    control.read_exact(&mut reply).unwrap();
    assert_eq!(reply[0], stage);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap();
    let out = std::path::Path::new("out");
    match mode.as_str() {
        "alone" => exit_now(if fork_early_exit(out).is_some() { 3 } else { 5 }),
        "threaded" => {
            let (_stop, wait) = std::sync::mpsc::channel::<()>();
            std::thread::spawn(move || wait.recv());
            exit_now(if fork_early_exit(out).is_some() { 3 } else { 4 });
        }
        "success" | "fallback" => {
            let mut channel = inherited(args.next().unwrap());
            let done = fork_early_exit(out).unwrap();
            checkpoint(&mut channel, b'B');
            notify_parent(done).unwrap();
            checkpoint(&mut channel, b'A');
            if mode == "fallback" {
                exit_now(3);
            }
            // The notification path must have redirected both standard streams.
            std::io::stdout().write_all(b"late output\n").unwrap();
            std::io::stdout().flush().unwrap();
            std::io::stderr().write_all(b"late error\n").unwrap();
            exit_now(3);
        }
        "drop" => {
            drop(fork_early_exit(out).unwrap());
            exit_now(19);
        }
        "signal" => {
            let _done = fork_early_exit(out).unwrap();
            nix::sys::signal::raise(nix::sys::signal::Signal::SIGKILL).unwrap();
            exit_now(5);
        }
        "lock" => {
            let mut channel = inherited(args.next().unwrap());
            let mut held = Some(inherited(args.next().unwrap()));
            let _done = fork_early_exit_closing(out, &mut held).unwrap();
            checkpoint(&mut channel, b'L');
            drop(held.take().unwrap());
            checkpoint(&mut channel, b'U');
            exit_now(27);
        }
        "realtime" => {
            reraise(args.next().unwrap().parse::<i32>().unwrap());
            exit_now(5);
        }
        _ => exit_now(77),
    }
}
