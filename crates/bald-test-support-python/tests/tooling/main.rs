use std::fs::{self, File, FileTimes};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use serde_json::Value;

mod artifacts;
#[cfg(unix)]
mod benchmark;
#[cfg(unix)]
mod binary_verifiers;
mod chromium_comparison;
#[cfg(unix)]
mod elf_exports;
#[cfg(unix)]
mod elf_runtime;
#[cfg(unix)]
mod gold;
#[cfg(unix)]
mod guards;
mod incremental_oracle;
#[cfg(unix)]
mod ld64_cross;
#[cfg(unix)]
mod pgo;
#[cfg(unix)]
mod platform_benchmarks;
mod publication;
#[cfg(unix)]
mod reference_lld;
#[cfg(unix)]
mod routing;
#[cfg(unix)]
mod run_with;
#[cfg(target_os = "linux")]
mod subreaper;
#[cfg(unix)]
mod upstream_suites;
mod validation_helpers;
#[cfg(unix)]
mod wasm_partial;
#[cfg(unix)]
mod wasm_partial_size;
#[cfg(unix)]
mod wasm_validation;
mod windows_app_comparison;
mod windows_iterations;
mod windows_link_sets;

fn workspace() -> &'static Path {
    static ROOT: bald_par::Once<PathBuf> = bald_par::Once::new();
    ROOT.get_or_init(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap())
}

fn python() -> Command {
    static INTERPRETER: bald_par::Once<PathBuf> = bald_par::Once::new();
    let interpreter = INTERPRETER.get_or_init(|| {
        let output = successful(bald_test_support_python::command().args(["-c", "import sys; print(sys.executable)"]));
        PathBuf::from(String::from_utf8(output.stdout).unwrap().trim_end())
    });
    let mut command = Command::new(interpreter);
    command.arg("-B").env("PYTHONPATH", workspace().join("scripts"));
    command
}

fn python_with(package: &str) -> Command {
    let mut command = bald_test_support_python::uv();
    command
        .args(["run", "--managed-python", "--python", "3.13", "--no-project", "--with", package, "python", "-B"])
        .env("PYTHONPATH", workspace().join("scripts"));
    command
}

#[cfg(unix)]
fn executable(path: &Path, contents: &str) {
    fs::write(path, contents).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

const COMMAND_TIMEOUT: Duration = Duration::from_secs(30);

#[cfg(unix)]
fn run(command: &mut Command) -> Output {
    run_with_timeout(command, COMMAND_TIMEOUT)
}

fn run_with_timeout(command: &mut Command, timeout: Duration) -> Output {
    let (output, timed_out) = output_with_timeout(command, timeout);
    assert!(!timed_out, "{command:?} timed out");
    output
}

fn successful(command: &mut Command) -> Output {
    successful_with_timeout(command, COMMAND_TIMEOUT)
}

fn successful_with_timeout(command: &mut Command, timeout: Duration) -> Output {
    let output = run_with_timeout(command, timeout);
    assert!(output.status.success(), "{command:?}: {}\n{}", output.status, String::from_utf8_lossy(&output.stderr));
    output
}

fn evaluate(code: &str, input: Value) -> Value {
    evaluate_with(&mut python(), code, input)
}

fn evaluate_with(command: &mut Command, code: &str, input: Value) -> Value {
    evaluate_with_timeout(command, code, input, COMMAND_TIMEOUT)
}

fn evaluate_with_timeout(command: &mut Command, code: &str, input: Value, timeout: Duration) -> Value {
    let program = format!(
        "import json, sys\nfrom script_support import load_script\ndata = json.loads(sys.argv[1])\n{code}\nprint(json.dumps(result))"
    );
    let output = successful_with_timeout(command.args(["-c", &program, &input.to_string()]), timeout);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!("{error}: invalid JSON from Python: {}", String::from_utf8_lossy(&output.stdout))
    })
}

fn rewrite_preserving_mtime(path: &Path, contents: &str) {
    let metadata = fs::metadata(path).unwrap();
    fs::write(path, contents).unwrap();
    File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(
            FileTimes::new().set_accessed(metadata.accessed().unwrap()).set_modified(metadata.modified().unwrap()),
        )
        .unwrap();
}
