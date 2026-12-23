//! A link that runs out of room for its output says so and leaves nothing.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_drivers::command_in;
use std::process::Command;

/// Stores to a mapping of the output fault where the file system has no
/// block for the page. No reservation is made on tmpfs, nor for an output
/// that replaces one, and the link was "killed by signal 7".
#[test]
fn a_full_file_system_is_reported() {
    let namespace = ["--user", "--map-root-user", "--mount", "sh", "-ec"];
    let mount = "mount -t tmpfs -o size=1m none room";
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::create_dir(dir.join("room")).unwrap();
    if !command_in("unshare", dir).args(namespace).arg(mount).output().is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: cannot mount a tmpfs");
        return;
    }
    for (name, words) in [("small", 1), ("large", 1 << 19)] {
        let source = format!(".globl _start\n_start: ret\n.data\n.fill {words}, 4, 1\n");
        std::fs::write(dir.join(format!("{name}.s")), source).unwrap();
        let assembled = Command::new("llvm-mc")
            .args(["-filetype=obj", "-triple=x86_64-linux-gnu", "-o"])
            .arg(dir.join(format!("{name}.o")))
            .arg(dir.join(format!("{name}.s")))
            .status();
        if !assembled.is_ok_and(|status| status.success()) {
            eprintln!("skipping: llvm-mc not installed");
            return;
        }
    }
    for flavor in ["ld.lld", "ld.bfd"] {
        for old in ["", "\"$0\" small.o -o room/a;"] {
            for fork in ["", "--no-fork"] {
                let link =
                    format!("{mount}; {old} set +e; \"$0\" large.o -o room/a {fork}; echo \"$?\"; ls -A room >&2");
                let out =
                    command_in("unshare", dir).args(namespace).arg(link).arg(bald_as(dir, flavor)).output().unwrap();
                let errors = String::from_utf8_lossy(&out.stderr);
                let case = format!("{flavor} {old} {fork}: {errors}");
                assert_eq!(out.stdout, b"1\n", "{case}");
                assert_eq!(errors.lines().count(), 1, "{case}");
                assert!(errors.contains("no room on the file system for the output file"), "{case}");
            }
        }
    }
}
