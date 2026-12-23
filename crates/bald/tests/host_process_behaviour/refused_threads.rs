//! A system that refuses new threads costs a link speed, or is reported.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_incremental::x86_64_asm;
use std::os::unix::{fs::PermissionsExt as _, process::CommandExt as _};
use std::path::Path;
use std::process::{Command, Output};

/// The kernel never limits root's processes: such a run links as this user.
const USER: u32 = 61_234;

/// Link `out` where the user can have at most `tasks` threads and processes.
fn link(dir: &Path, tasks: Option<usize>) -> Output {
    // A new user namespace counts its tasks from zero.
    let mut command = command_in("unshare", dir);
    command.arg("--user");
    if let Some(tasks) = tasks {
        command.arg("prlimit").arg(format!("--nproc={tasks}:{tasks}"));
    }
    command.arg("./ld.lld");
    command.args(["--threads=4", "--incremental", "start.o", "value.o", "-o", "out"]);
    command.env("BALD_INTERNAL_USER_CACHE", dir.join("user")).env_remove("BALD_CACHE");
    // SAFETY: only asks for the effective user.
    if unsafe { libc::geteuid() } == 0 {
        command.uid(USER);
    }
    command.output().unwrap()
}

fn runs(dir: &Path) -> Option<i32> {
    Command::new(dir.join("out")).status().unwrap().code()
}

/// Thread creation fails in a container at its `pids` limit and for a user at
/// `RLIMIT_NPROC`. The link panicked in whichever stage asked first.
#[test]
fn links_without_new_threads_finish_or_report_it() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o777)).unwrap();
    std::fs::copy(bald_executable(), dir.join("ld.lld")).unwrap();
    x86_64_asm(dir, "start", ".globl _start\n_start: call value\nmov %eax, %edi\nmov $60, %eax\nsyscall\n");
    // Enough symbols and bytes for every stage that uses threads.
    let mut rest: String = (0..4000)
        .map(|i| format!(".section .text.f{i},\"ax\"\n.globl f{i}\nf{i}: call f{}\nret\n", (i + 1) % 4000))
        .collect();
    rest.push_str(".data\n.fill 1048576, 8, 1\n");
    for value in 1..=3 {
        let source = format!(".globl value\nvalue: mov ${value}, %eax\nret\n{rest}");
        x86_64_asm(dir, &format!("value{value}"), &source);
    }
    let use_value = |value: i32| std::fs::copy(dir.join(format!("value{value}.o")), dir.join("value.o")).unwrap();
    use_value(1);
    let first = link(dir, None);
    if !first.status.success() {
        let errors = String::from_utf8_lossy(&first.stderr);
        assert!(errors.contains("unshare"), "{errors}");
        eprintln!("skipping: cannot link in a user namespace: {errors}");
        return;
    }
    let mut refused = 0;
    for tasks in 1..=12 {
        for cold in [true, false] {
            use_value(1);
            if cold {
                let _ = std::fs::remove_file(dir.join("out"));
            } else {
                assert!(link(dir, None).status.success());
            }
            use_value(2);
            let limited = link(dir, Some(tasks));
            let errors = String::from_utf8_lossy(&limited.stderr);
            let case = format!("{tasks} tasks, cold {cold}: {errors}");
            if limited.status.success() {
                assert_eq!(runs(dir), Some(2), "{case}");
            } else {
                refused += 1;
                assert!(errors.contains("error[environment]") && !errors.contains("panicked"), "{case}");
            }
            // Whatever that link left in the cache serves the next.
            use_value(3);
            let next = link(dir, None);
            assert!(next.status.success(), "after {case}{}", String::from_utf8_lossy(&next.stderr));
            assert_eq!(runs(dir), Some(3), "after {case}");
        }
    }
    assert!(refused > 0, "no link was ever refused a thread");
}
