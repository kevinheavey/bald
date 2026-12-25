//! Windows does not delete the last name of a program that runs, but a new copy must take its place.
#![cfg(windows)]

use bald_output_retain::{path_beside, retain};
use std::path::PathBuf;

#[test]
fn a_running_program_does_not_keep_its_copy_in_place() {
    let dir = tempfile::tempdir().unwrap();
    let (output, cache) = (dir.path().join("app.exe"), dir.path().join("app.exe.cache"));
    let system = PathBuf::from(std::env::var_os("SystemRoot").unwrap()).join("System32/cmd.exe");
    std::fs::copy(system, &output).unwrap();
    let keep = || bald_test_support_par::par(|par| retain(par, &output, &cache));
    keep();
    std::fs::remove_file(&output).unwrap();
    // It reads its input until that ends.
    let mut running = std::process::Command::new(path_beside(&cache))
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .spawn()
        .unwrap();
    for contents in [b"next", b"last"] {
        let _ = std::fs::remove_file(&output);
        std::fs::write(&output, contents).unwrap();
        keep();
        assert_eq!(std::fs::read(path_beside(&cache)).unwrap(), contents);
    }
    drop(running.stdin.take());
    running.wait().unwrap();
    keep();
    let aside = |entry: std::io::Result<std::fs::DirEntry>| entry.unwrap().path().extension().unwrap() == "old";
    assert!(!std::fs::read_dir(dir.path()).unwrap().any(aside), "the old program is still there");
}
