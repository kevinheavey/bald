use std::fs;
use std::path::PathBuf;
use std::process::Command;

use super::{executable, python, run, successful, workspace};

const PRINT_RUST_LLD: &str = "import reference_lld; print(reference_lld.rust_lld())";

#[test]
#[ignore = "requires the validation Python toolchain"]
fn relative_target_directory_yields_flavors_that_run_elsewhere() {
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let linker = root.join("rust-lld");
    executable(&linker, "#!/bin/sh\necho 'LLD 23.1.0 (compatible with GNU linkers)'\n");
    let output = successful(
        python()
            .arg(workspace().join("scripts/reference_lld.py"))
            .arg("ld.lld")
            .current_dir(root)
            .env("BALD_REFERENCE_LLD", &linker)
            .env("CARGO_TARGET_DIR", "target"),
    );
    let flavor = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim_end());
    assert!(flavor.starts_with(root.canonicalize().unwrap().join("target/reference-lld")), "{flavor:?}");
    let elsewhere = root.join("elsewhere");
    fs::create_dir(&elsewhere).unwrap();
    let version = successful(Command::new(flavor).current_dir(elsewhere).arg("--version"));
    assert!(version.stdout.starts_with(b"LLD 23"), "{version:?}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn relative_override_is_resolved_from_the_workspace() {
    let temporary = tempfile::tempdir_in(workspace()).unwrap();
    let root = temporary.path().canonicalize().unwrap();
    let linker = root.join("rust-lld");
    fs::write(&linker, "").unwrap();
    let elsewhere = root.join("nested");
    fs::create_dir(&elsewhere).unwrap();
    let output = successful(
        python()
            .args(["-c", PRINT_RUST_LLD])
            .current_dir(elsewhere)
            .env("BALD_REFERENCE_LLD", linker.strip_prefix(workspace()).unwrap()),
    );
    assert_eq!(PathBuf::from(String::from_utf8(output.stdout).unwrap().trim_end()), linker);
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn missing_rustc_reports_the_reference_override() {
    let temporary = tempfile::tempdir().unwrap();
    let result = run(python()
        .args(["-c", PRINT_RUST_LLD])
        .env_remove("BALD_REFERENCE_LLD")
        .env("RUSTC", temporary.path().join("no-rustc")));
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    assert!(String::from_utf8_lossy(&result.stderr).contains("BALD_REFERENCE_LLD"), "{result:?}");
}
