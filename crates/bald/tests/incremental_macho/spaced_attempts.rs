#![cfg(unix)]

use bald_test_support_drivers::command_in;
use bald_test_support_incremental::{checked, compile_asm, fixture, read_output};
use std::path::Path;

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
        command_in(bald_test_support_base::bald_executable(), dir)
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

#[test]
fn a_resting_link_patched_in_place_ends_the_rest() {
    let temp = fixture();
    let dir = temp.path();
    compile_asm(dir, "arm64-apple-macos11", "fill", ".data\n.globl _padding\n_padding:.space 16384\n");
    let edit = |attr: &str, body: &str| {
        let source = format!(".section __TEXT,__custom,{attr}\n.globl _foo\n_foo:{body};ret\n");
        compile_asm(dir, "arm64-apple-macos11", "edit", &format!("{source}.subsections_via_symbols\n"));
    };
    let attr = |step: usize| if step.is_multiple_of(2) { "regular,pure_instructions" } else { "regular" };
    let mov = |value: usize| format!("mov w0,#{value}");
    edit(attr(0), &mov(0));
    link(dir, "--incremental", true);
    for step in 1..4 {
        edit(attr(step), &mov(step));
        let log = link(dir, "--incremental", true);
        assert!(log.contains("fast relink declined") && !log.contains("attempts were refused"), "{log}");
    }
    // A resting link whose edit only changes an instruction is patched in
    // place...
    edit(attr(3), &mov(40));
    let log = link(dir, "--incremental", true);
    assert!(log.contains("incremental link resting: 3 more links") && log.contains("patch-link"), "{log}");
    // ...and the next link tries the patch again, whose state still
    // describes the image: a function that grows is placed anew.
    edit(attr(3), &format!("{};nop;nop", mov(41)));
    let log = link(dir, "--incremental", true);
    assert!(log.contains("patch-link") && !log.contains("resting") && !log.contains("declined"), "{log}");
}

/// Patches are weighed against what the last link in full took. A null link
/// noted its own few milliseconds there, and the next patches, each slower
/// than that, counted as lost: typst's next four links were made in full.
#[test]
fn only_a_link_in_full_is_what_patches_are_weighed_against() {
    let temp = fixture();
    let dir = temp.path();
    compile_asm(dir, "arm64-apple-macos11", "fill", ".data\n.globl _padding\n_padding:.space 16384\n");
    let edit = |value: usize| {
        let source = format!(".text\n.globl _foo\n_foo:mov w0,#{value};ret\n.subsections_via_symbols\n");
        compile_asm(dir, "arm64-apple-macos11", "edit", &source);
    };
    edit(0);
    link(dir, "--incremental", true);
    let record = dir.join("cache.elf-refused");
    let mut bytes = std::fs::read(&record).unwrap();
    // The third word is that link's milliseconds.
    bytes[8..12].copy_from_slice(&77_777u32.to_le_bytes());
    std::fs::write(&record, &bytes).unwrap();
    let log = link(dir, "--incremental", true);
    assert!(log.contains("null-link"), "{log}");
    assert_eq!(std::fs::read(&record).unwrap()[8..12], bytes[8..12], "a null link");
    edit(1);
    let log = link(dir, "--incremental", true);
    assert!(log.contains("patch-link"), "{log}");
    assert_eq!(std::fs::read(&record).unwrap()[8..12], bytes[8..12], "a patch");
}
