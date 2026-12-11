#![cfg(unix)]

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use bald_sha256::sha256;
use serde_json::{Value, json};

const VERSION: &str = "0.258.0";
const CHECKSUM: &str = "d9a61719f93a87b16d325921e251800c4833f8fab50fa21c7de73aed50086313";
const ARCHIVE: &str = "wasmparser-0.258.0.crate";

fn digest(path: &Path) -> String {
    sha256(&fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display())))
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn run(command: &mut Command) {
    let output = command.output().unwrap_or_else(|error| panic!("{command:?}: {error}"));
    assert!(
        output.status.success(),
        "{command:?}: {}\n{}{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn cargo_home() -> PathBuf {
    std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").expect("set CARGO_HOME or HOME")).join(".cargo"))
}

fn upstream_archive(directory: &Path, offline: bool) -> PathBuf {
    let cache = cargo_home().join("registry/cache");
    let mut archives: Vec<_> = fs::read_dir(cache)
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .map(|entry| entry.path().join(ARCHIVE))
        .filter(|path| path.is_file())
        .collect();
    archives.sort_unstable();
    let archive = if let Some(path) = archives.into_iter().next() {
        path
    } else {
        assert!(!offline, "upstream crate archive is not cached");
        let path = directory.join(ARCHIVE);
        run(Command::new("curl")
            .args(["--fail", "--silent", "--show-error", "--location", "--max-time", "60"])
            .arg("--output")
            .arg(&path)
            .arg(format!("https://static.crates.io/crates/wasmparser/{ARCHIVE}")));
        path
    };
    assert_eq!(digest(&archive), CHECKSUM, "upstream archive checksum mismatch");
    archive
}

fn manifest(fork: &Path, upstream: &Path) -> String {
    let fork = json!(fork);
    let upstream = json!(upstream);
    format!(
        r#"[package]
name = "bald-wasmparser-differential"
version = "0.0.0"
edition = "2024"

[features]
try-op = ["fork/try-op", "upstream/try-op"]

[dependencies]
fork = {{ package = "wasmparser", path = {fork} }}
upstream = {{ package = "wasmparser-upstream", path = {upstream} }}
wasm-smith = "=0.258.0"
arbitrary = "1.4.2"
# The handwritten WAT fixtures are all core modules.
wat = {{ version = "=1.258.0", default-features = false }}

# Optimize both validators. The driver only generates and checks one corpus.
[profile.release]
opt-level = 0

[profile.release.package.wasmparser]
opt-level = 3

[profile.release.package.wasmparser-upstream]
opt-level = 3

# The rollback check starts in a fresh directory each time.
[profile.dev]
incremental = false
debug = "line-tables-only"
"#
    )
}

fn fork_sources(root: &Path, directory: &Path, hashes: &mut serde_json::Map<String, Value>) {
    for entry in fs::read_dir(directory).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            fork_sources(root, &path, hashes);
        } else if path.extension().is_some_and(|suffix| suffix == "rs") {
            let relative = path.strip_prefix(root).unwrap().to_str().unwrap();
            hashes.insert(relative.into(), json!(digest(&path)));
        }
    }
}

fn compare(directory: &Path, modules: usize, try_op: bool) {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let offline = std::env::var_os("BALD_WASMPARSER_OFFLINE").is_some();
    let archive = upstream_archive(directory, offline);
    run(Command::new("tar")
        .arg("-xzf")
        .arg(archive)
        .arg("-C")
        .arg(directory)
        .args(["--no-same-owner", "--no-same-permissions"]));
    let upstream = directory.join(format!("wasmparser-{VERSION}"));
    let cargo_toml = upstream.join("Cargo.toml");
    let source = fs::read_to_string(&cargo_toml).unwrap();
    let renamed = source.replacen("name = \"wasmparser\"", "name = \"wasmparser-upstream\"", 1);
    assert_ne!(renamed, source, "upstream crate package entry changed");
    fs::write(cargo_toml, renamed).unwrap();

    let fork = workspace.join("third-party/wasmparser");
    let fixtures = workspace.join("scripts/fixtures/wasmparser-fork");
    fs::create_dir(directory.join("src")).unwrap();
    fs::copy(fixtures.join("main.rs"), directory.join("src/main.rs")).unwrap();
    fs::copy(fixtures.join("Cargo.lock"), directory.join("Cargo.lock")).unwrap();
    let cargo_toml = directory.join("Cargo.toml");
    fs::write(&cargo_toml, manifest(&fork, &upstream)).unwrap();

    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut command = Command::new(cargo);
    command
        .current_dir(directory)
        .env("CARGO_TARGET_DIR", directory.join("target"))
        .args(["run", "--locked", "--manifest-path"])
        .arg(cargo_toml);
    for name in ["RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"] {
        command.env_remove(name);
    }
    if try_op {
        command.env("RUSTFLAGS", "--cfg=debug_check_try_op").args(["--features", "try-op"]);
    } else {
        command.arg("--release");
    }
    if offline {
        command.arg("--offline");
    }
    command.arg("--").arg(modules.to_string());
    if let Ok(paths) = std::env::var("BALD_WASMPARSER_INPUTS") {
        for path in
            serde_json::from_str::<Vec<PathBuf>>(&paths).expect("BALD_WASMPARSER_INPUTS must be a JSON array of paths")
        {
            let path = if path.is_absolute() { path } else { workspace.join(path) };
            command.arg(path.canonicalize().unwrap());
        }
    }
    let argv: Vec<OsString> =
        std::iter::once(command.get_program()).chain(command.get_args()).map(OsString::from).collect();
    let log = directory.join("build.log");
    let output = command.stderr(Stdio::from(fs::File::create(&log).unwrap())).output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    print!("{stdout}");
    let mut hashes = serde_json::Map::new();
    fork_sources(&fork, &fork.join("src"), &mut hashes);
    let report = json!({
        "upstream_version": VERSION,
        "upstream_archive_sha256": CHECKSUM,
        "command": argv.iter().map(|arg| arg.to_string_lossy()).collect::<Vec<_>>(),
        "try_op": try_op,
        "exit_code": output.status.code(),
        "summary": stdout.trim(),
        "fork_source_sha256": hashes,
    });
    fs::write(directory.join("results.json"), format!("{report:#}\n")).unwrap();
    assert!(output.status.success(), "differential check failed; see {}", log.display());
}

fn check(default_modules: usize, try_op: bool) {
    let modules = std::env::var("BALD_WASMPARSER_MODULES")
        .map_or(default_modules, |value| value.parse().expect("BALD_WASMPARSER_MODULES must be an integer"));
    assert!(modules > 0, "modules must be positive");
    let directory = if let Some(path) = std::env::var_os("BALD_WASMPARSER_ORACLE_DIRECTORY") {
        let path = PathBuf::from(path);
        let path =
            if path.is_absolute() { path } else { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(path) };
        fs::create_dir(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        path.canonicalize().unwrap()
    } else {
        tempfile::Builder::new().prefix("bald-wasmparser-oracle-").tempdir().unwrap().keep()
    };
    println!("Wasmparser differential artifacts: {}", directory.display());
    compare(&directory, modules, try_op);
}

#[test]
#[ignore = "builds a checksummed upstream release and compares the validator corpus"]
fn matches_upstream() {
    check(2000, false);
}

#[test]
#[ignore = "builds both versions with rollback-state assertions enabled"]
fn matches_upstream_with_try_op_rollback() {
    check(200, true);
}
