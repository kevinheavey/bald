//! Running the CLI audit's commands, recording its checks, scheduling its
//! tasks across threads and writing its report.

mod process;
pub mod report;
mod rsp;
pub mod schedule;

use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::time::Duration;

use bald_test_support_cli_audit_oracle::drivers::{Driver, binary, is_gnu};
use bald_test_support_cli_audit_oracle::text::{Profile, has_panic, profile};

use crate::rsp::response_file;

/// Written over an output before a command that must not replace it.
pub const SENTINEL: &[u8] = b"previous output must survive a rejected command\n";

/// What every task shares: where the binaries and work live, the timeout,
/// and the environment each command runs in.
pub struct Audit {
    pub directory: PathBuf,
    pub work: PathBuf,
    pub timeout: Duration,
    environment: Vec<(OsString, OsString)>,
}

impl Audit {
    /// The caller's environment without Bald's variables, with the cache off,
    /// two threads, no color and the C locale.
    pub fn new(directory: PathBuf, work: PathBuf, timeout: Duration) -> Self {
        let mut environment: BTreeMap<OsString, OsString> =
            std::env::vars_os().filter(|(key, _)| !key.as_encoded_bytes().starts_with(b"BALD_")).collect();
        for (key, value) in
            [("BALD_CACHE", "0"), ("BALD_THREADS", "2"), ("DEBUGINFOD_URLS", ""), ("NO_COLOR", "1"), ("LC_ALL", "C")]
        {
            environment.insert(key.into(), value.into());
        }
        Self { directory, work, timeout, environment: environment.into_iter().collect() }
    }
}

/// How a command ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    /// The exit status; a signal as its negated number, as Python reports it.
    Code(i32),
    Timeout,
}

/// One command and what it showed.
#[derive(Clone, Debug)]
pub struct Invocation {
    /// The command as given, before any response file.
    pub command: Vec<OsString>,
    pub response: bool,
    pub cwd: PathBuf,
    pub exit: Exit,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// The reference linker's run of the same link, where a check compares.
    pub reference: Option<Box<Invocation>>,
}

impl Invocation {
    pub fn ok(&self) -> bool {
        self.exit == Exit::Code(0)
    }

    pub fn failed(&self) -> bool {
        !self.ok()
    }

    pub fn profile(&self) -> Profile {
        profile(self.ok(), &self.stderr)
    }
}

/// A failed check.
#[derive(Clone, Debug)]
pub struct Finding {
    pub driver: &'static str,
    pub contract: &'static str,
    pub case: String,
    pub detail: String,
    pub result: Invocation,
}

/// The four ways each Bald command is given: the universal and standalone
/// binaries, each with direct arguments and with a response file.
pub const FRONTENDS: [(&str, bool); 4] =
    [("universal", false), ("universal", true), ("standalone", false), ("standalone", true)];

/// `rsp` or `argv`, as case names spell the transport.
pub fn transport(response: bool) -> &'static str {
    if response { "rsp" } else { "argv" }
}

/// A command line under construction.
#[derive(Clone, Debug, Default)]
pub struct Args(pub Vec<OsString>);

impl Args {
    pub fn arg(mut self, arg: impl AsRef<OsStr>) -> Self {
        self.0.push(arg.as_ref().to_owned());
        self
    }

    pub fn args<I: IntoIterator<Item = S>, S: AsRef<OsStr>>(mut self, args: I) -> Self {
        self.0.extend(args.into_iter().map(|arg| arg.as_ref().to_owned()));
        self
    }
}

/// `prefix` followed by `path`, as one argument.
pub fn joined(prefix: &str, path: impl AsRef<OsStr>) -> OsString {
    let mut arg = OsString::from(prefix);
    arg.push(path.as_ref());
    arg
}

/// One unit of the audit: a driver's contract, or part of one, with its own
/// counts. Tasks run in parallel; their results merge in task order.
pub struct Task<'a> {
    pub audit: &'a Audit,
    pub driver: &'a Driver,
    pub findings: Vec<Finding>,
    pub checks: BTreeMap<&'static str, usize>,
    pub invocations: usize,
}

impl<'a> Task<'a> {
    pub fn new(audit: &'a Audit, driver: &'a Driver) -> Self {
        Self { audit, driver, findings: Vec::new(), checks: BTreeMap::new(), invocations: 0 }
    }

    /// Run `command` in `cwd`, with its arguments after the launcher in a
    /// response file when `response` is set.
    pub fn invoke(&mut self, command: Args, cwd: &Path, response: bool) -> Invocation {
        let direct = command.0;
        let mut run = direct.clone();
        if response {
            let rsp = cwd.join("arguments.rsp");
            let (launcher, text) = response_file(&direct);
            if let Err(error) = std::fs::write(&rsp, text) {
                panic!("cannot write {}: {error}", rsp.display());
            }
            run.truncate(launcher);
            run.push(joined("@", &rsp));
        }
        self.invocations += 1;
        let (exit, stdout, stderr) = process::run(&run, cwd, &self.audit.environment, self.audit.timeout);
        Invocation { command: direct, response, cwd: cwd.to_path_buf(), exit, stdout, stderr, reference: None }
    }

    /// Count a check of `contract`, and record `result` when it fails.
    pub fn check(&mut self, condition: bool, contract: &'static str, case: &str, result: &Invocation, detail: &str) {
        *self.checks.entry(contract).or_default() += 1;
        if !condition {
            self.findings.push(Finding {
                driver: self.driver.name,
                contract,
                case: case.to_owned(),
                detail: detail.to_owned(),
                result: result.clone(),
            });
        }
    }

    /// No command may crash, time out or panic.
    pub fn health(&mut self, case: &str, result: &Invocation) {
        self.check(matches!(result.exit, Exit::Code(code) if code >= 0), "no-crash-or-timeout", case, result, "");
        self.check(!has_panic(&result.stderr), "no-panic", case, result, "");
    }

    /// The Bald launcher for `frontend`: GNU drivers through their argv[0]
    /// alias, the others through `-flavor`.
    pub fn bald(&self, frontend: &str, incremental: bool) -> Args {
        let driver = self.driver;
        let package = if frontend == "universal" { "bald" } else { driver.package };
        let alias = match driver.name {
            "elf-gnu" => Some("ld.bfd"),
            "mingw-gnu" => Some("x86_64-w64-mingw32-ld.bfd"),
            _ => None,
        };
        let executable = match alias {
            Some(alias) => binary(&self.audit.work.join("drivers").join(frontend), alias),
            None => binary(&self.audit.directory, package),
        };
        let flavor: &[&str] = if is_gnu(driver.name) { &[] } else { &["-flavor", driver.flavor] };
        Args::default().arg(executable).args(flavor).arg("--no-fork").arg(if incremental {
            "--incremental"
        } else {
            "--no-incremental"
        })
    }

    /// The reference linker, alone.
    pub fn reference(&self) -> Args {
        Args::default().arg(&self.driver.reference)
    }
}

/// A file's contents, or `None` when it is not a regular file.
pub fn read_bytes(path: &Path) -> Option<Vec<u8>> {
    if path.is_file() { std::fs::read(path).ok() } else { None }
}

/// Remove `path` if it exists.
pub fn remove(path: &Path) {
    match std::fs::remove_file(path) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => {
            panic!("cannot remove {}: {error}", path.display())
        }
        Ok(()) | Err(_) => {}
    }
}

/// Write `data` to `path`, or stop the task.
pub fn write(path: &Path, data: &[u8]) {
    if let Err(error) = std::fs::write(path, data) {
        panic!("cannot write {}: {error}", path.display());
    }
}

/// A file's SHA-256, as lowercase hex.
pub fn sha256_file(path: &Path) -> std::io::Result<String> {
    let digest = bald_sha256::sha256(&std::fs::read(path)?);
    Ok(digest.iter().map(|byte| format!("{byte:02x}")).collect())
}
