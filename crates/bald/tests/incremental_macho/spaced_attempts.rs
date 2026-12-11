#![cfg(unix)]

use bald_test_support_incremental::{checked, compile_asm, fixture, read_output};
use std::path::Path;
use std::process::Command;

const ARGS: &[&str] = &[
    "--no-fork",
    "--threads=1",
    "--stats",
    "-dylib",
    "-arch",
    "arm64",
    "-platform_version",
    "macos",
    "11",
    "11",
    "-install_name",
    "/spaced",
    "edit.o",
    "fill.o",
];

/// Link to `out` with the cache, spacing every refused attempt, or to
/// `scratch/out` without a cache in `mode` (`--incremental` or
/// `--no-incremental`).
fn link(dir: &Path, mode: &str, cached: bool) -> String {
    checked(
        Command::new(bald_test_support_base::bald_executable())
            .current_dir(dir)
            .args(ARGS)
            .arg(mode)
            .args(["-o", if cached { "out" } else { "scratch/out" }])
            .env("BALD_CACHE", if cached { dir.join("cache").into_os_string() } else { "0".into() })
            .env("BALD_INTERNAL_REPLACE_SPACING", "eager"),
    )
}

#[test]
fn refused_patches_are_spaced_and_resting_links_write_the_plain_layout() {
    let temp = fixture();
    let dir = temp.path();
    compile_asm(dir, "arm64-apple-macos11", "fill", ".data\n.globl _padding\n_padding:.space 16384\n");
    // Each edit flips the section's attributes, which no patch takes.
    let edit = |step: usize| {
        let attr = if step.is_multiple_of(2) { "regular,pure_instructions" } else { "regular" };
        let source = format!(".section __TEXT,__custom,{attr}\n.globl _foo\n_foo:mov w0,#{step};ret\n");
        compile_asm(dir, "arm64-apple-macos11", "edit", &format!("{source}.subsections_via_symbols\n"));
    };
    let matches_fresh = |mode: &str| {
        link(dir, mode, false);
        read_output(dir.join("out")).unwrap() == read_output(dir.join("scratch/out")).unwrap()
    };
    edit(0);
    link(dir, "--incremental", true);
    // Three refusals in a row...
    for step in 1..4 {
        edit(step);
        let log = link(dir, "--incremental", true);
        assert!(log.contains("fast relink declined") && !log.contains("attempts were refused"), "{log}");
        assert!(matches_fresh("--incremental"));
    }
    // ...and the next three links rest: no attempt, and the output a
    // --no-incremental link writes.
    for (step, left) in (4..7).zip([3, 2, 1]) {
        edit(step);
        let log = link(dir, "--incremental", true);
        let unit = if left == 1 { "link" } else { "links" };
        assert!(log.contains(&format!("incremental link resting: {left} more {unit}")), "{log}");
        assert!(!log.contains("patch-load:"), "{log}");
        assert!(!matches_fresh("--incremental") && matches_fresh("--no-incremental"));
    }
    // The last link not tried keeps the incremental layout for the next,
    // which tries again.
    edit(7);
    let log = link(dir, "--incremental", true);
    assert!(log.contains("its last 3 attempts were refused: 0 more links before the next"), "{log}");
    assert!(matches_fresh("--incremental"));
    edit(8);
    let log = link(dir, "--incremental", true);
    assert!(log.contains("fast relink declined") && !log.contains("attempts were refused"), "{log}");
    assert!(!log.contains("resting"), "{log}");
    assert!(matches_fresh("--incremental"));
}
