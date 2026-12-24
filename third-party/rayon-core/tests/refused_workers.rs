//! A global pool wider than the system's limit on threads.
#![cfg(target_os = "linux")]

use std::os::unix::{fs::PermissionsExt, process::CommandExt};
use std::process::{Command, Output};

const CHILD: &str = "RAYON_CORE_TEST_REFUSED_WORKERS";
/// The kernel never limits root's threads: such a run tests as this user.
const USER: u32 = 61_234;

/// The workers that started before one was refused had not exited yet when the
/// pool was built again with one worker, so that was refused as well.
#[test]
fn one_worker_replaces_a_pool_the_limit_refuses() {
    if std::env::var_os(CHILD).is_some() {
        println!("workers: {}", rayon_core::current_num_threads());
        return;
    }
    // Where the other user can run it.
    let dir = std::env::temp_dir().join(format!("rayon-core-refused-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();
    let test = dir.join("test");
    std::fs::copy(std::env::current_exe().unwrap(), &test).unwrap();
    let run = |threads: usize| -> std::io::Result<Output> {
        // A new user namespace counts its threads from zero.
        let mut command = Command::new("unshare");
        command.args(["--user", "prlimit", "--nproc=40:40"]).arg(&test);
        command.args(["--exact", "one_worker_replaces_a_pool_the_limit_refuses", "--nocapture"]);
        command.current_dir("/").env(CHILD, "1").env("RAYON_NUM_THREADS", threads.to_string());
        // SAFETY: only asks for the effective user.
        if unsafe { libc::geteuid() } == 0 {
            command.uid(USER).gid(USER);
        }
        command.output()
    };
    let workers = |output: &Output, count: usize| {
        String::from_utf8_lossy(&output.stdout).contains(&format!("workers: {count}\n"))
    };
    let within = run(8);
    let refused: Vec<_> = (0..10).map(|_| run(64)).collect();
    std::fs::remove_dir_all(&dir).unwrap();
    if !within.as_ref().is_ok_and(|output| workers(output, 8)) {
        eprintln!("skipping: cannot run in a user namespace: {within:?}");
        return;
    }
    for output in refused {
        let output = output.unwrap();
        assert!(output.status.success() && workers(&output, 1), "{output:?}");
    }
}
