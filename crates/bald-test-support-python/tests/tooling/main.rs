#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

mod benchmark;
mod guards;
mod portability;
mod reference_lld;
mod routing;
mod run_with;
#[cfg(target_os = "linux")]
mod subreaper;
mod wasm_partial;

fn workspace() -> &'static Path {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    ROOT.get_or_init(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap())
}

fn python() -> Command {
    static INTERPRETER: OnceLock<PathBuf> = OnceLock::new();
    let interpreter = INTERPRETER.get_or_init(|| {
        let output = successful(bald_test_support_python::command().args(["-c", "import sys; print(sys.executable)"]));
        PathBuf::from(String::from_utf8(output.stdout).unwrap().trim_end())
    });
    let mut command = Command::new(interpreter);
    command.arg("-B").env("PYTHONPATH", workspace().join("scripts"));
    command
}

fn executable(path: &Path, contents: &str) {
    fs::write(path, contents).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn run(command: &mut Command) -> Output {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(30));
    assert!(!timed_out, "{command:?} timed out");
    output
}

fn successful(command: &mut Command) -> Output {
    let output = run(command);
    assert!(output.status.success(), "{command:?}: {}\n{}", output.status, String::from_utf8_lossy(&output.stderr));
    output
}
