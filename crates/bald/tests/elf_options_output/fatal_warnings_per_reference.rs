#![cfg(target_os = "linux")]
//! GNU ld 2.44 rejects unsupported -z keywords under the final fatal policy;
//! ld.lld 23 promotes their warnings to errors. Neither adds a summary line.
use bald_test_support_base::bald_bfd_executable;
use std::process::Command;

#[test]
fn fatal_warnings_and_unknown_z_follow_each_reference() {
    let dir = std::env::temp_dir().join(format!("bald-fatal-warnings-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("w.s"), ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    assert!(Command::new("as").current_dir(&dir).args(["w.s", "-o", "w.o"]).status().unwrap().success());
    let run = |args: &[&str]| {
        let out =
            Command::new(bald_bfd_executable()).env("BALD_CACHE", "0").current_dir(&dir).args(args).output().unwrap();
        (out.status.success(), String::from_utf8(out.stderr).unwrap())
    };
    let (ok, stderr) = run(&["-flavor", "ld.bfd", "--fatal-warnings", "-z", "foo", "w.o", "-o", "out"]);
    assert!(!ok);
    assert_eq!(stderr, "bald: error[invalid-invocation]: unsupported option: -z foo\n");
    for args in [&["-z", "foo", "--fatal-warnings"][..], &["--fatal-warnings", "-z", "foo"][..]] {
        let (ok, stderr) = run(&[&["-flavor", "ld.lld"][..], args, &["w.o", "-o", "out"]].concat());
        assert!(!ok, "{args:?}");
        assert_eq!(stderr, "bald: error: unknown -z value: foo\n", "{args:?}");
    }
    let (ok, stderr) = run(&["-flavor", "ld.lld", "-z", "foo", "w.o", "-o", "out"]);
    assert!(ok);
    assert_eq!(stderr, "bald: warning: unknown -z value: foo\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// GNU ld 2.44 keeps an earlier SONAME over an empty one at once, but warns
/// about a final empty SONAME after reading the whole command line, so `-w`
/// and a later `--fatal-warnings` apply to it and a later name cancels it.
#[test]
fn gnu_empty_soname_warning_follows_the_whole_command_line() {
    let dir = std::env::temp_dir().join(format!("bald-empty-soname-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("w.s"), ".globl f\nf: ret\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    assert!(Command::new("as").current_dir(&dir).args(["w.s", "-o", "w.o"]).status().unwrap().success());
    let run = |args: &[&str]| {
        let out = Command::new(bald_bfd_executable())
            .env("BALD_CACHE", "0")
            .current_dir(&dir)
            .args([&["-flavor", "ld.bfd", "-shared", "w.o", "-o", "out"][..], args].concat())
            .output()
            .unwrap();
        (out.status.success(), String::from_utf8(out.stderr).unwrap())
    };
    let ignored = "bald: warning: SONAME must not be empty string; ignored\n";
    assert_eq!(run(&["-soname=", "--fatal-warnings"]), (false, ignored.to_owned()));
    assert_eq!(run(&["-soname=", "-soname=", "--fatal-warnings"]), (false, ignored.to_owned()));
    assert_eq!(run(&["--fatal-warnings", "-soname=", "-soname", "x"]), (true, String::new()));
    assert_eq!(run(&["-soname=", "-w"]), (true, String::new()));
    let kept = "bald: warning: SONAME must not be empty string; keeping previous one\n";
    assert_eq!(run(&["-soname", "x", "-soname=", "--fatal-warnings"]), (true, kept.to_owned()));
    assert_eq!(run(&["--fatal-warnings", "-h", "x", "-soname="]), (false, kept.to_owned()));
    assert_eq!(run(&["-w", "-soname=x", "-soname="]), (true, String::new()));
    // An option that the general loop reads gives the same.
    assert_eq!(run(&["-soname=x", "-soname=", "--no-map-whole-files", "-soname="]), (true, kept.repeat(2)));
    assert_eq!(run(&["-soname=", "--no-map-whole-files"]), (true, ignored.to_owned()));
    let _ = std::fs::remove_dir_all(&dir);
}
