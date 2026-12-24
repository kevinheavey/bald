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

/// The cache is written through a mapping too, after the output is complete:
/// a link that waited for it (`--no-fork`) was "killed by signal 7" then.
#[test]
fn a_full_cache_file_system_only_costs_the_cache() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::create_dir(dir.join("home")).unwrap();
    // Every function has a record in the cache.
    let functions: String = (0..4000)
        .map(|i| format!(".section .text.f{i},\"ax\"\n.globl f{i}\nf{i}: call f{}\n", (i + 1) % 4000))
        .collect();
    std::fs::write(dir.join("a.s"), format!(".globl _start\n_start: call f0\n{functions}")).unwrap();
    let assemble =
        command_in("llvm-mc", dir).args(["-filetype=obj", "-triple=x86_64-linux-gnu", "-o", "a.o", "a.s"]).status();
    if !assemble.is_ok_and(|status| status.success()) {
        eprintln!("skipping: llvm-mc not installed");
        return;
    }
    let linker = bald_as(dir, "ld.lld");
    for size in ["64k", "256k", "512k", "1m"] {
        for fork in ["", "--no-fork"] {
            // The second link meets whatever the first could keep.
            let link = format!(
                "mount -t tmpfs -o size={size} none home || exit 77; export BALD_INTERNAL_USER_CACHE=$PWD/home; unset BALD_CACHE; \
                 for link in 1 2; do \"$0\" --incremental {fork} a.o -o out; done; ls -AR home >&2"
            );
            let out = command_in("unshare", dir)
                .args(["--user", "--map-root-user", "--mount", "sh", "-ec", &link])
                .arg(&linker)
                .output()
                .unwrap();
            if out.status.code() == Some(77) || String::from_utf8_lossy(&out.stderr).starts_with("unshare:") {
                eprintln!("skipping: cannot mount a tmpfs");
                return;
            }
            let case = format!("{size} {fork}: {:?} {}", out.status, String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{case}");
            assert!(dir.join("out").is_file(), "{case}");
            std::fs::remove_file(dir.join("out")).unwrap();
        }
    }
}
