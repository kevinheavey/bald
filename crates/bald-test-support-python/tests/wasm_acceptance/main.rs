#![cfg(unix)]

use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

mod emscripten;
mod resolution;
mod rust_application;

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn directory(variable: &str, prefix: &str) -> PathBuf {
    if let Some(path) = std::env::var_os(variable) {
        let path = absolute(path);
        fs::create_dir_all(&path).unwrap();
        path.canonicalize().unwrap()
    } else {
        tempfile::Builder::new().prefix(prefix).tempdir().unwrap().keep()
    }
}

fn absolute(path: impl AsRef<Path>) -> PathBuf {
    let path = path.as_ref();
    if path.is_absolute() { path.to_path_buf() } else { workspace().join(path) }
}

fn required_path(variable: &str) -> PathBuf {
    absolute(std::env::var_os(variable).unwrap_or_else(|| panic!("set {variable}")))
}

fn canonical_linkers() -> Vec<PathBuf> {
    let value = std::env::var_os("BALD_TEST_WASM_LINKERS").expect("set BALD_TEST_WASM_LINKERS");
    let linkers: Vec<_> = std::env::split_paths(&value).map(|path| absolute(path).canonicalize().unwrap()).collect();
    assert!(!linkers.is_empty(), "at least one Bald linker is required");
    linkers
}

fn tool(var: &str, default: &str) -> OsString {
    std::env::var_os(var).unwrap_or_else(|| OsString::from(default))
}

fn sha(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn digest(path: &Path) -> String {
    sha(&fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display())))
}

fn save(path: &Path, report: &Value) {
    fs::write(path, format!("{report:#}\n")).unwrap();
}

fn logged(command: &mut Command, path: &Path, stdin: Option<&str>) -> Output {
    if let Some(stdin) = stdin {
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(stdin.as_bytes()).unwrap();
        file.rewind().unwrap();
        command.stdin(file);
    }
    let argv = std::iter::once(command.get_program())
        .chain(command.get_args())
        .map(OsStr::to_string_lossy)
        .collect::<Vec<_>>();
    let mut log = File::create(path).unwrap();
    writeln!(log, "{}", json!(argv)).unwrap();
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(600));
    log.write_all(&output.stdout).unwrap();
    log.write_all(&output.stderr).unwrap();
    assert!(!timed_out, "{command:?} timed out; see {}", path.display());
    output
}

fn checked(command: &mut Command, path: &Path) -> String {
    let output = logged(command, path, None);
    assert!(output.status.success(), "{command:?}: {}; see {}", output.status, path.display());
    String::from_utf8(output.stdout).unwrap()
}
