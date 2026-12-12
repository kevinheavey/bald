//! Reproducers from open LLD issues (github.com/llvm/llvm-project) run against Bald.
//!
//! Each test is named after the LLD issue it ports and asserts the behaviour
//! the issue (or link.exe) says is right; tests marked `#[ignore]` record
//! bugs Bald shares with LLD.
#![cfg(not(windows))]

mod malformed_objects;
mod option_semantics;

use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, bald_as_lld_link, has, output_with_timeout, run, stderr, tools};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

/// Whether clang (for COFF), llvm-readobj and yaml2obj are all present.
fn coff_tools() -> bool {
    if !tools() || !has("yaml2obj") {
        eprintln!("skipping: clang, llvm-readobj or yaml2obj is missing");
        return false;
    }
    true
}

/// `yaml` assembled by yaml2obj into `<name>.obj`.
fn yaml_object(t: &P, name: &str, yaml: &str) -> PathBuf {
    let source = write_fixture(t.path(&format!("{name}.yaml")), yaml);
    let object = t.path(&format!("{name}.obj"));
    run(Command::new("yaml2obj").arg(&source).arg("-o").arg(&object));
    object
}

/// Overwrite bytes of `path` at `offset`.
fn patch(path: &Path, offset: usize, bytes: &[u8]) {
    let mut data = std::fs::read(path).unwrap();
    data[offset..offset + bytes.len()].copy_from_slice(bytes);
    std::fs::write(path, data).unwrap();
}

/// Bald as `lld-link` with `args`, bounded so a runaway link fails the test.
fn bald_link(t: &P, args: &[&str]) -> Output {
    let mut command = bald_as_lld_link(t.dir.path());
    command.env_remove("LINK").env_remove("_LINK_").args(args);
    let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(120));
    assert!(!timed_out, "bald {args:?} did not finish: {}", stderr(&output));
    output
}

/// The link ended normally (success or a reported error), not in a panic or
/// a signal.
fn assert_no_crash(output: &Output, what: &str) {
    let text = stderr(output);
    assert!(matches!(output.status.code(), Some(0 | 1)), "{what}: abnormal exit {:?}: {text}", output.status);
    assert!(!text.contains("panicked"), "{what}: {text}");
}

/// The link was refused with a diagnostic, cleanly.
fn assert_rejected(output: &Output, what: &str) {
    assert_no_crash(output, what);
    assert!(!output.status.success(), "{what}: the malformed input was accepted");
    assert!(stderr(output).contains("error"), "{what}: no diagnostic: {}", stderr(output));
}
