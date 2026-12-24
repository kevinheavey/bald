use std::env;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io::{Seek, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::output_with_timeout;
use serde_json::{Value, json};

mod graphs;
mod native;

const LINK_TIMEOUT: Duration = Duration::from_secs(60);

type Result<T> = std::result::Result<T, Failure>;

#[derive(Debug)]
enum Failure {
    Unavailable(String),
    Check(String),
}

impl Failure {
    fn check(message: impl Into<String>) -> Self {
        Self::Check(message.into())
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unavailable(message) | Self::Check(message) => formatter.write_str(message),
        }
    }
}

impl From<std::io::Error> for Failure {
    fn from(error: std::io::Error) -> Self {
        Self::Check(error.to_string())
    }
}

fn run(command: &mut Command, timeout: Duration) -> Result<Output> {
    let (output, timed_out) = output_with_timeout(command, timeout);
    if timed_out {
        return Err(Failure::check(format!("{command:?} timed out")));
    }
    Ok(output)
}

fn checked(command: &mut Command) -> Result<Output> {
    let output = run(command, LINK_TIMEOUT)?;
    if !output.status.success() {
        return Err(Failure::check(format!(
            "{command:?}\nexit {}\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(output)
}

fn executable(name: &OsStr) -> Option<PathBuf> {
    if Path::new(name).components().count() > 1 {
        let path = std::path::absolute(name).ok()?;
        return path.is_file().then_some(path);
    }
    env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .map(|directory| directory.join(name))
        .find(|candidate| candidate.is_file())
}

fn tool(variable: &str, default: &str) -> Result<PathBuf> {
    let name = env::var_os(variable).unwrap_or_else(|| OsString::from(default));
    executable(&name).ok_or_else(|| Failure::Unavailable(format!("missing tool: {name:?}")))
}

fn enabled(variable: &str) -> bool {
    env::var_os(variable).is_some_and(|value| value == "1")
}

fn scripts() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts").canonicalize().unwrap()
}

fn candidate() -> PathBuf {
    env::var_os("BALD_TEST_LINKER").map_or_else(bald_executable, PathBuf::from).canonicalize().unwrap()
}

struct Tools {
    python: PathBuf,
    gcc: PathBuf,
    objcopy: PathBuf,
}

impl Tools {
    fn new() -> Result<Self> {
        Ok(Self {
            python: tool("BALD_TEST_CTF_PYTHON", "python3")?,
            gcc: tool("BALD_TEST_CTF_CC", "gcc")?,
            objcopy: tool("BALD_TEST_CTF_OBJCOPY", "objcopy")?,
        })
    }

    fn oracle(&self, operation: &str, input: Value) -> Result<Value> {
        self.request("native_ctf_oracle.py", operation, input)
    }

    fn graph(&self, operation: &str, input: Value) -> Result<Value> {
        self.request("native_ctf_graphs.py", operation, input)
    }

    fn request(&self, helper: &str, operation: &str, input: Value) -> Result<Value> {
        let mut stdin = tempfile::tempfile()?;
        serde_json::to_writer(&mut stdin, &input).map_err(std::io::Error::other)?;
        stdin.flush()?;
        stdin.rewind()?;
        let output =
            checked(Command::new(&self.python).arg("-B").arg(scripts().join(helper)).arg(operation).stdin(stdin))?;
        let receipt: Value = serde_json::from_slice(&output.stdout).map_err(|error| {
            Failure::check(format!("{helper} {operation}: {error}\n{}", String::from_utf8_lossy(&output.stdout)))
        })?;
        if let Some(reason) = receipt["unavailable"].as_str() {
            Err(Failure::Unavailable(reason.to_owned()))
        } else if let Some(error) = receipt["error"].as_str() {
            Err(Failure::check(error))
        } else {
            receipt
                .get("value")
                .cloned()
                .ok_or_else(|| Failure::check(format!("missing response from {helper} {operation}")))
        }
    }

    fn compare(&self, reference: &Path, candidate: &Path, output: &Path, proof: Option<&Path>) -> Result<()> {
        self.oracle("compare", json!([reference, candidate, output, proof]))?;
        Ok(())
    }

    fn shim(&self, work: &Path) -> Result<PathBuf> {
        let source = work.join("deny-libctf.c");
        fs::copy(scripts().join("fixtures/native-ctf/deny-libctf.c"), &source)?;
        let shim = work.join("deny-libctf.so");
        checked(Command::new(&self.gcc).args(["-shared", "-fPIC"]).arg(source).args(["-ldl", "-o"]).arg(&shim))?;
        Ok(shim)
    }

    fn ctf_section(&self, option: &str, raw: &Path, input: &Path, output: Option<&Path>) -> Result<()> {
        let mut assignment = OsString::from(".ctf=");
        assignment.push(raw);
        let mut command = Command::new(&self.objcopy);
        command.arg(option).arg(assignment).arg(input);
        if let Some(output) = output {
            command.arg(output);
        }
        checked(&mut command)?;
        Ok(())
    }
}

fn write_json(path: &Path, value: &Value) -> Result<()> {
    let output = format!("{}\n", serde_json::to_string_pretty(value).map_err(std::io::Error::other)?);
    fs::write(path, output)?;
    Ok(())
}

fn remove(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error.into()),
    }
}

fn check_directory(test: &str, run: impl FnOnce(&Path) -> Result<()>) {
    let temp = tempfile::Builder::new().prefix("bald-ctf-").tempdir().unwrap();
    let location = env::var_os("BALD_TEST_CTF_WORK").map(PathBuf::from);
    let work = location.as_ref().map_or_else(|| temp.path().to_path_buf(), |root| root.join(test));
    fs::create_dir_all(&work).unwrap();
    let work = work.canonicalize().unwrap();
    match run(&work) {
        Ok(()) => {}
        Err(Failure::Unavailable(reason)) => eprintln!("skipping: CTF {test}: {reason}"),
        Err(Failure::Check(error)) => {
            if location.is_none() {
                let _ = temp.keep();
            }
            panic!("CTF {test} failed; artifacts in {}:\n{error}", work.display());
        }
    }
}

pub(super) fn check_native() {
    check_directory("native", native::suite);
}

pub(super) fn check_graphs() {
    check_directory("graphs", graphs::suite);
}

pub(super) fn prepare_benchmark() {
    assert!(env::var_os("BALD_TEST_CTF_WORK").is_some(), "set BALD_TEST_CTF_WORK");
    check_directory("bench", native::prepare_benchmark);
}

fn snapshot_digest(path: &Path) -> Result<String> {
    let result = checked(Command::new("sha256sum").arg(path))?;
    let digest = String::from_utf8_lossy(&result.stdout).split_whitespace().next().unwrap().to_owned();
    Ok(digest)
}

fn object_paths(directory: &Path, base: &str, count: usize) -> (Vec<PathBuf>, Vec<PathBuf>) {
    (0..count)
        .map(|index| {
            let raw = directory.join(format!("{base}-{index}.ctf"));
            let object = raw.with_extension("o");
            (raw, object)
        })
        .unzip()
}
