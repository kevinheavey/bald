use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_sha256::sha256;
use bald_test_support_drivers::output_with_timeout;
use serde_json::Value;

pub const BACKEND: &str = "lib/bald/wasm-lto";
pub const SOURCE: &str = "int helper(int x) { return x*2; } int unused(void) { return 99; }";
pub const CALLER: &str = "extern int helper(int); int result(void) { return helper(21); }";
pub const CHECK: &str = r#"
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
if (e.result() !== 42) process.exit(1);
"#;
pub const PREVIOUS: &[u8] = b"previous output";

pub fn run(command: &mut Command) -> Output {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    assert!(!timed_out, "{command:?} timed out");
    output
}

pub fn checked(command: &mut Command) -> Output {
    let output = run(command);
    assert!(output.status.success(), "{command:?}: {}\n{}", output.status, String::from_utf8_lossy(&output.stderr));
    output
}

pub fn bin(name: &str) -> String {
    format!("{name}{}", std::env::consts::EXE_SUFFIX)
}

pub fn tool(var: &str, fallback: &str) -> PathBuf {
    let name = std::env::var_os(var).unwrap_or_else(|| fallback.into());
    find_tool(&name).unwrap_or_else(|| panic!("could not locate {name:?} (set {var})"))
}

pub fn find_tool(name: &OsStr) -> Option<PathBuf> {
    let path = Path::new(name);
    if path.components().count() > 1 {
        return std::path::absolute(path).ok();
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .flat_map(|directory| {
            let mut suffixed = OsString::from(name);
            suffixed.push(std::env::consts::EXE_SUFFIX);
            [directory.join(name), directory.join(suffixed)]
        })
        .find(|file| file.is_file())
        .and_then(|path| std::path::absolute(path).ok())
}

pub fn load(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

pub fn digest(path: &Path) -> String {
    let bytes = fs::read(path).unwrap_or_else(|error| panic!("{path:?}: {error}"));
    sha256(&bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

pub fn checked_manifest(package: &Path) -> Value {
    let metadata = load(&package.join("package.json"));
    for (name, expected) in metadata["sha256"].as_object().unwrap() {
        assert_eq!(expected, &digest(&package.join(name)), "{name}");
    }
    metadata
}
