use std::fs;
use std::path::Path;
use std::process::Command;

use super::{executable, python, run, successful, workspace};

fn with_fake_cargo(root: &Path, script: &str) -> Command {
    executable(&root.join("cargo"), script);
    let path = std::env::join_paths(
        std::iter::once(root.to_path_buf()).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    let mut command = python();
    command.env("PATH", path);
    command
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn required_linux_gate_rejects_skips_empty_runs_and_failures() {
    let temporary = tempfile::tempdir().unwrap();
    let check = r#"
import os
from script_support import load_script
load_script("test-linux-portability.py").check(["-p", "fixture"], os.environ)
"#;
    for (text, cargo_status, expected) in [
        ("test result: ok. 1 passed; 0 failed;", 0, 0),
        ("skipping: required tool unavailable\ntest result: ok. 1 passed; 0 failed;", 0, 1),
        ("test result: ok. 0 passed; 0 failed;", 0, 1),
        ("test result: ok. 1 passed; 0 failed;", 101, 1),
    ] {
        let mut command =
            with_fake_cargo(temporary.path(), "#!/bin/sh\nprintf '%s\\n' \"$TEST_OUTPUT\"\nexit \"$TEST_STATUS\"\n");
        command.args(["-c", check]).env("TEST_OUTPUT", text).env("TEST_STATUS", cargo_status.to_string());
        let result = run(&mut command);
        assert_eq!(result.status.code(), Some(expected), "{text}: {result:?}");
        assert_eq!(String::from_utf8_lossy(&result.stdout).trim_end(), text);
        if expected != 0 {
            assert!(String::from_utf8_lossy(&result.stderr).contains("Required portability test failed or skipped"));
        }
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn required_linux_gate_runs_all_groups_with_a_symlinked_temp_directory() {
    let temporary = tempfile::tempdir().unwrap();
    let log = temporary.path().join("cargo-calls");
    let mut command = with_fake_cargo(
        temporary.path(),
        r#"#!/bin/sh
case "$TMPDIR" in *" "*) ;; *) exit 2 ;; esac
test -h "$TMPDIR" && test -d "$TMPDIR" && test "$TMPDIR" = "$TMP" && test "$TMPDIR" = "$TEMP" || exit 3
printf '%s\n' "$*" >> "$TEST_CALLS"
printf '%s\n' 'test result: ok. 1 passed; 0 failed;'
"#,
    );
    command.arg(workspace().join("scripts/test-linux-portability.py")).env("TEST_CALLS", &log);
    successful(&mut command);
    assert_eq!(fs::read_to_string(log).unwrap().lines().count(), 7);
}
