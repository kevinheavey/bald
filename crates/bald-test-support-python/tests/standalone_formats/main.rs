use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

mod help;
mod outputs;
mod routing;

const NAMES: [&str; 5] = ["bald", "bald-elf", "bald-macho", "bald-pe", "bald-wasm"];

struct Binaries(PathBuf);

impl Binaries {
    fn new() -> Self {
        let path = PathBuf::from(env::var_os("BALD_TEST_RELEASE_DIR").expect("set BALD_TEST_RELEASE_DIR"));
        let binaries = Self(std::path::absolute(path).unwrap());
        for name in NAMES {
            assert!(binaries.path(name).is_file(), "missing binary: {:?}", binaries.path(name));
        }
        binaries
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(format!("{name}{}", env::consts::EXE_SUFFIX))
    }

    fn linker(&self, name: &str) -> Command {
        Command::new(self.path(name))
    }
}

struct Output {
    status: ExitStatus,
    stdout: String,
    stderr: String,
}

fn run(command: &mut Command, success: bool) -> Output {
    if !command.get_envs().any(|(key, _)| key == "BALD_CACHE") {
        command.env("BALD_CACHE", "0");
    }
    if !command.get_envs().any(|(key, _)| key == "BALD_THREADS") {
        command.env("BALD_THREADS", "2");
    }
    command.env("DEBUGINFOD_URLS", "");
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    let stdout = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
    let stderr = String::from_utf8_lossy(&output.stderr).replace("\r\n", "\n");
    assert!(
        !timed_out && output.status.code().is_some() && output.status.success() == success,
        "{command:?}: timed out={timed_out}, status={}\n{stdout}{stderr}",
        output.status
    );
    Output { status: output.status, stdout, stderr }
}

fn ok(command: &mut Command) -> String {
    run(command, true).stdout
}

fn fail(command: &mut Command) -> String {
    run(command, false).stderr
}

fn text(path: &Path) -> &str {
    path.to_str().expect("UTF-8 fixture path")
}

fn bytes(path: &Path) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|error| panic!("{path:?}: {error}"))
}

fn remove(path: &Path) {
    match fs::remove_file(path) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => panic!("{path:?}: {error}"),
    }
}

fn response(path: &Path, args: &[&str]) -> String {
    let lines: Vec<_> = args.iter().map(|arg| serde_json::to_string(arg).unwrap()).collect();
    fs::write(path, lines.join("\n") + "\n").unwrap();
    format!("@{}", path.display())
}

struct Fixture {
    name: &'static str,
    object: PathBuf,
    flags: &'static [&'static str],
}

fn fixture(name: &'static str, triple: &str, flags: &'static [&'static str], source: &Path) -> Fixture {
    let object = source.with_file_name(format!("{name}.o"));
    ok(Command::new("clang")
        .arg(format!("--target={triple}"))
        .args(["-c", "-O1", "-fno-stack-protector"])
        .arg(source)
        .arg("-o")
        .arg(&object));
    Fixture { name, object, flags }
}

struct Inputs {
    elf: Fixture,
    macho: Fixture,
    pe: Fixture,
    wasm: Fixture,
    source: PathBuf,
}

impl Inputs {
    fn new(root: &Path) -> Self {
        let source = root.join("entry.c");
        fs::write(&source, "int value=42; int entry(void){return value;}\n").unwrap();
        Self {
            elf: fixture("bald-elf", "x86_64-unknown-linux-gnu", &["--no-fork", "-e", "entry"], &source),
            macho: fixture(
                "bald-macho",
                "x86_64-apple-macos11.0",
                &[
                    "--no-fork",
                    "-static",
                    "-e",
                    "_entry",
                    "-arch",
                    "x86_64",
                    "-platform_version",
                    "macos",
                    "11.0",
                    "11.0",
                ],
                &source,
            ),
            pe: fixture("bald-pe", "x86_64-pc-windows-msvc", &["--no-fork", "-e", "entry"], &source),
            wasm: fixture("bald-wasm", "wasm32-unknown-unknown", &["--no-entry", "--export=entry"], &source),
            source,
        }
    }

    fn all(&self) -> [&Fixture; 4] {
        [&self.elf, &self.macho, &self.pe, &self.wasm]
    }
}

#[test]
#[ignore = "requires all five prebuilt linker binaries"]
fn help_versions_personalities_and_early_diagnostics() {
    help::check(&Binaries::new());
}

#[test]
#[ignore = "requires all five prebuilt linker binaries, Clang, and tar"]
fn response_files_reproducers_and_link_outputs() {
    let binaries = Binaries::new();
    let work = tempfile::tempdir().unwrap();
    let inputs = Inputs::new(work.path());
    outputs::check(&binaries, &inputs, work.path());
}

#[test]
#[ignore = "requires all five prebuilt linker binaries and Clang"]
fn format_selection_and_warning_policies() {
    let binaries = Binaries::new();
    let work = tempfile::tempdir().unwrap();
    let inputs = Inputs::new(work.path());
    routing::check(&binaries, &inputs, work.path());
}
