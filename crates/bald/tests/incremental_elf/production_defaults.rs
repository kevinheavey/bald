//! CI runs these separately from comparisons that fix the linker policy.
//! Cargo supplies the test overrides even if the workflow unsets them.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_elf::elf_harness::driver;
use std::fs;
use std::process::Command;

fn link(t: &TestDir, output: &str, flags: &[&str]) -> String {
    let mut cc = driver(t, "cc");
    cc.env_remove("BALD_INTERNAL_REPLACE_SPACING")
        .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
        .env_remove("BALD_INCREMENTAL")
        .env_remove("BALD_CACHE")
        .args(["-pie", "-Wl,--no-fork,--stats"])
        .args(flags)
        .arg("-o")
        .arg(t.path(output))
        .arg(t.path("main.o"))
        .arg(t.path("lib.o"));
    if output == "fresh" {
        cc.env("BALD_CACHE", "0");
    }
    let result = output_ok(&mut cc, "link with cc");
    String::from_utf8(result.stderr).unwrap()
}

fn edit(t: &mut TestDir, n: u32) {
    let source = format!("__thread int data[{n}] = {{{n}}}; int value(void) {{ return ++data[0]; }}");
    t.compile("lib.c", &source, &["-g"]);
}

fn fixture() -> TestDir {
    let mut t = TestDir::new();
    t.compile("main.c", "#include <stdio.h>\nint value(void); int main(void) { printf(\"%d\\n\", value()); }", &["-g"]);
    edit(&mut t, 1);
    t
}

#[test]
#[ignore = "run by the Linux production-default CI step"]
fn debug_and_optimized_links_choose_the_expected_layout() {
    let t = fixture();
    let image = |flags: &[&str]| {
        link(&t, "fresh", flags);
        fs::read(t.path("fresh")).unwrap()
    };
    let incremental = image(&["-Wl,--incremental"]);
    let compact = image(&["-Wl,--no-incremental"]);
    assert_ne!(incremental.len(), compact.len());
    assert!(image(&[]) == incremental, "debug link did not choose the incremental layout");
    assert!(image(&["-Wl,-O1"]) == compact, "optimized link kept incremental padding");
}

#[test]
#[ignore = "run by the Linux production-default CI step"]
fn edits_and_backoff_match_fresh_links() {
    let mut t = fixture();
    let cache = t.path(".app.bald-cache.d/app.bald-cache");
    let history = t.path(".app.bald-cache.d/app.bald-cache.elf-refused");
    let first = link(&t, "app", &[]);
    assert!(first.contains("cache preparation deferred (first link)") && !cache.exists(), "{first}");
    let second = link(&t, "app", &[]);
    assert!(cache.is_file() && history.is_file(), "cache or adaptive policy inactive: {second}");
    let unchanged = link(&t, "app", &[]);
    assert!(unchanged.contains("null-link"), "{unchanged}");

    // Exercise normal TLS growth, then simulate five refusals with three
    // links left to wait. Avoid relying on the runner's speed to trigger it.
    for n in 2..=6 {
        if n == 3 {
            let mut record = fs::read(&history).unwrap();
            record[..4].copy_from_slice(&5u32.to_le_bytes());
            record[4..8].copy_from_slice(&3u32.to_le_bytes());
            fs::write(&history, record).unwrap();
        }
        edit(&mut t, n);
        let log = link(&t, "app", &[]);
        if n == 2 {
            // A full link is valid, but the first TLS edit has no prior failure.
            assert!(!log.contains("which was not laid out again last time"), "{log}");
        } else if n == 3 {
            assert!(log.contains("resting: 2 more links"), "{log}");
        }
        link(&t, "fresh", &[]);
        let run = |name| output_ok(&mut Command::new(t.path(name)), name).stdout;
        let expected = run("fresh");
        assert_eq!(expected, format!("{}\n", n + 1).as_bytes());
        assert_eq!(run("app"), expected, "edit {n}: {log}");
    }
    let recovered = link(&t, "app", &[]);
    assert!(recovered.contains("null-link"), "cache did not recover after backoff: {recovered}");
}
