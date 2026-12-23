#![cfg(not(windows))]
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_drivers::{CheckedCommand, command_in};

use std::process::Command;

const ENTRY: &str = ".text\n.globl _start\n_start: mov $42,%edi; mov $60,%eax; syscall\n";

/// A cache no link has used: with `BALD_CACHE=0` nothing could patch the
/// output, and the default would be the plain layout whatever else decides.
fn unused_cache(t: &TestDir) -> std::path::PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    t.path(&format!("unused{}.cache", NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)))
}

/// Links take the incremental layout unless the command line looks like a
/// release build or says otherwise. The object carries debug information,
/// which leaves the default to the command line.
#[test]
fn links_are_incremental_by_default_and_release_links_are_not() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ENTRY, &["-g"]);
    let link = |flags: &[&str]| {
        command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "-o", "out", "entry.o"])
            .args(flags)
            .env("BALD_CACHE", unused_cache(&t))
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .checked_output();
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        bald_test_support_incremental::read_output(t.path("out")).unwrap()
    };
    let incremental = link(&["--incremental"]);
    let full = link(&["--no-incremental"]);
    assert_ne!(incremental, full);
    assert_eq!(link(&[]), incremental);
    assert_eq!(link(&["--gc-sections"]), link(&["--gc-sections", "--incremental"]));
    for release in [&["-O1"][..], &["--icf=all"]] {
        let mut forced = release.to_vec();
        forced.push("--no-incremental");
        assert_eq!(link(release), link(&forced), "{release:?}");
        forced.pop();
        forced.push("--incremental");
        assert_ne!(link(release), link(&forced), "{release:?}");
    }
}

/// With nothing on the command line to go by, the link's own objects
/// decide: debug information keeps the layout, its absence drops it. The
/// compiler's startup objects do not count.
#[test]
fn objects_without_debug_information_link_in_full_by_default() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("debug.s", ENTRY, &["-g"]);
    t.compile("release.s", ENTRY, &[]);
    t.compile("crt1.s", ".text\n.globl helper\nhelper: ret\n", &["-g"]);
    let link = |inputs: &[&str], flags: &[&str]| {
        command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "-o", "out"])
            .args(inputs)
            .args(flags)
            .env("BALD_CACHE", unused_cache(&t))
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .env_remove("COLLECT_GCC_OPTIONS")
            .checked_output();
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        bald_test_support_incremental::read_output(t.path("out")).unwrap()
    };
    assert_eq!(link(&["debug.o"], &[]), link(&["debug.o"], &["--incremental"]));
    assert_eq!(link(&["release.o"], &[]), link(&["release.o"], &["--no-incremental"]));
    assert_ne!(link(&["release.o"], &[]), link(&["release.o"], &["--incremental"]));
    // A startup object built with -g does not make a release link incremental.
    assert_eq!(link(&["crt1.o", "release.o"], &[]), link(&["crt1.o", "release.o"], &["--no-incremental"]));
    // Objects named by a script given as an input, or by a response file,
    // decide as they would as operands.
    t.write("release.ld", "INPUT(release.o)\n");
    t.write("debug.ld", "GROUP(debug.o)\n");
    t.write("release.rsp", "release.o\n");
    assert_eq!(link(&["release.ld"], &[]), link(&["release.o"], &["--no-incremental"]));
    assert_eq!(link(&["@release.rsp"], &[]), link(&["release.o"], &["--no-incremental"]));
    assert_eq!(link(&["debug.ld"], &[]), link(&["debug.o"], &["--incremental"]));
}

/// `BALD_INCREMENTAL` is `--incremental` or `--no-incremental` for a
/// command line that gives neither, and either option wins over it. It
/// holds whatever the defaults would choose, the test switch included.
#[test]
fn incremental_variable_stands_for_the_options() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ENTRY, &["-g"]);
    let link = |flags: &[&str], variable: Option<&str>| {
        let mut command = Command::new(bald_executable());
        command.current_dir(t.dir.path()).args(["--no-fork", "-o", "out", "entry.o"]).args(flags);
        command.env("BALD_CACHE", "0");
        match variable {
            Some(value) => command.env("BALD_INCREMENTAL", value),
            None => command.env_remove("BALD_INCREMENTAL"),
        };
        command.checked_output();
        assert_eq!(run(&t.path("out")).status.code(), Some(42));
        bald_test_support_incremental::read_output(t.path("out")).unwrap()
    };
    let incremental = link(&["--incremental"], None);
    let full = link(&["--no-incremental"], None);
    assert_ne!(incremental, full);
    // -O1 makes the default full: the variable turns the layout on all the
    // same, as `--incremental` does.
    assert_eq!(link(&["-O1"], Some("1")), link(&["-O1", "--incremental"], None));
    assert_eq!(link(&[], Some("1")), incremental);
    assert_eq!(link(&[], Some("0")), full);
    assert_eq!(link(&["--no-incremental"], Some("1")), full);
    assert_eq!(link(&["--incremental"], Some("0")), incremental);
    for refused in ["", "yes", "on", "2"] {
        let output = command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "-o", "refused", "entry.o"])
            .env("BALD_INCREMENTAL", refused)
            .output()
            .unwrap();
        assert!(!output.status.success(), "BALD_INCREMENTAL={refused:?} accepted");
        assert!(String::from_utf8_lossy(&output.stderr).contains("BALD_INCREMENTAL"), "{refused:?}");
    }
}

/// A reused output keeps the layout of the link that wrote it, so a relink
/// whose layout is decided otherwise by nothing on its command line
/// (`BALD_INCREMENTAL`, or a GCC driver's `-O2` in `COLLECT_GCC_OPTIONS`)
/// links in full, as a fresh link would, and back again.
#[test]
fn relinks_follow_a_layout_decided_off_the_command_line() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.compile("entry.s", ENTRY, &["-g"]);
    let link = |output: &str, env: &[(&str, &str)]| {
        command_in(bald_executable(), t.dir.path())
            .args(["--no-fork", "-o", output, "entry.o"])
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INCREMENTAL")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
            .env_remove("COLLECT_GCC_OPTIONS")
            .envs(env.iter().copied())
            .checked_output();
        assert_eq!(run(&t.path(output)).status.code(), Some(42));
        bald_test_support_incremental::read_output(t.path(output)).unwrap()
    };
    let fresh =
        |env: &[(&str, &str)]| link("fresh", &[env, &[("BALD_CACHE", unused_cache(&t).to_str().unwrap())]].concat());
    let (on, off) = (fresh(&[]), fresh(&[("BALD_INCREMENTAL", "0")]));
    assert_ne!(on, off);
    for decided_off in [("BALD_INCREMENTAL", "0"), ("COLLECT_GCC_OPTIONS", "'-O2'")] {
        assert_eq!(fresh(&[decided_off]), off, "{decided_off:?}");
        // The output's first link defers its cache; the next ones keep it.
        for _ in 0..3 {
            link("out", &[]);
        }
        assert_eq!(link("out", &[]), on);
        for _ in 0..2 {
            assert_eq!(link("out", &[decided_off]), off, "{decided_off:?}");
        }
        assert_eq!(link("out", &[]), on, "{decided_off:?}");
    }
}
