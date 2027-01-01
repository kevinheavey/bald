//! Single-threaded, one-shot client for the two LTO session paths.
use bald_lto_process::{prepare, spawn};
use bald_pool_topology::{inherited_cpus, remember_inherited_cpus};
use nix::sched::{CpuSet, sched_setaffinity};
use nix::unistd::Pid;
use std::fs::{File, read_to_string};
use std::io::{Read, Write};
use std::os::fd::FromRawFd;

fn mask() -> String {
    read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find(|s| s.starts_with("Cpus_allowed_list:"))
        .unwrap()
        .to_owned()
}

fn serve(mut socket: File, inherited: bool) {
    assert_eq!(std::env::var_os("BALD_INTERNAL_VERIFY_OUTPUT").is_some(), inherited);
    let mut request = [0u8; 5];
    socket.read_exact(&mut request).unwrap();
    assert_eq!(&request, b"start");
    let cpus = mask();
    socket.write_all(&(cpus.len() as u32).to_le_bytes()).unwrap();
    socket.write_all(cpus.as_bytes()).unwrap();
    let mut action = [0u8; 1];
    socket.read_exact(&mut action).unwrap();
    if action[0] == 1 {
        std::process::exit(29);
    }
    assert_eq!(action[0], 0);
    socket.write_all(b"done").unwrap();
}

fn prestarted(file: File) -> anyhow::Result<()> {
    serve(file, true);
    Ok(())
}

fn no_children() {
    use rustix::io::Errno;
    use rustix::process::{WaitOptions, waitpid};
    assert!(matches!(waitpid(None, WaitOptions::NOHANG), Err(Errno::CHILD)));
}

fn main() {
    let mode = std::env::args().nth(1).unwrap();
    if mode == "isolated" {
        // SAFETY: the exec endpoint is the sole owner of descriptor zero.
        serve(unsafe { File::from_raw_fd(0) }, false);
        return;
    }
    let fork = mode.starts_with("fork");
    assert!(fork || mode.starts_with("exec"));
    assert!(std::env::var_os("BALD_INTERNAL_VERIFY_OUTPUT").is_some());
    assert_eq!(std::fs::read_dir("/proc/self/task").unwrap().count(), 1);
    let original = mask();
    // SAFETY: the standalone program has only its initial thread. No
    // plugins are loaded, and the one guard stays live through the session.
    let guard = if fork { Some(unsafe { prepare(prestarted) }.unwrap()) } else { None };
    if mode == "fork-cancel" {
        drop(guard);
        no_children();
        println!("cancelled");
        return;
    }
    remember_inherited_cpus();
    let inherited = inherited_cpus().unwrap();
    let mut single = CpuSet::new();
    single.set(inherited[0]).unwrap();
    sched_setaffinity(Pid::from_raw(0), &single).unwrap();
    let narrow = mask();
    assert_eq!(narrow == original, inherited.len() == 1);
    session(&mode, fork, &original, &narrow);
    if mode == "fork-reuse" {
        // The saved descriptor must have been consumed exactly once.
        session("exec", false, &original, &narrow);
    }
    drop(guard);
    no_children();
    println!("session {}", inherited.len());
}

fn session(mode: &str, fork: bool, original: &str, narrow: &str) {
    let (mut worker, mut socket) = spawn(if fork { "unused" } else { "isolated" }).unwrap();
    socket.write_all(b"start").unwrap();
    let mut width = [0u8; 4];
    socket.read_exact(&mut width).unwrap();
    assert_eq!(u32::from_le_bytes(width) as usize, original.len());
    let mut reply = vec![0u8; original.len()];
    socket.read_exact(&mut reply).unwrap();
    assert_eq!(&reply[..], original.as_bytes());
    assert_eq!(mask().as_str(), narrow);
    if mode.ends_with("drop") {
        drop(worker);
    } else {
        let killed = mode.ends_with("kill");
        let exited = mode.ends_with("exit");
        if killed {
            worker.kill().unwrap();
        } else if exited {
            socket.write_all(&[1]).unwrap();
        } else {
            socket.write_all(&[0]).unwrap();
            let mut word = [0u8; 4];
            socket.read_exact(&mut word).unwrap();
            assert_eq!(&word, b"done");
        }
        let status = worker.wait().unwrap();
        assert_eq!(status.success(), !exited && !killed);
        assert_eq!(
            status.code(),
            if killed {
                None
            } else if exited {
                Some(29)
            } else {
                Some(0)
            }
        );
        assert!(worker.wait().is_err());
        assert!(worker.kill().is_err());
    }
    let mut word = [0u8; 1];
    assert_eq!(socket.read(&mut word).unwrap(), 0);
    no_children();
}
