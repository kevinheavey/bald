//! Survey CLI contracts across drivers, frontends and response files.
//!
//! Build all five binaries first. This discovery runner collects every
//! finding; it deliberately has no blanket expected-failure list. Reports and
//! fixtures belong outside the checkout. See scripts/README.md for scope and
//! triage.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use bald_test_support_cli_audit_contracts::{
    compatibility, links, operands, ownership, paths, reproduction, streams, warnings,
};
use bald_test_support_cli_audit_modes::{macho, mingw, wasm};
use bald_test_support_cli_audit_oracle::drivers::{Driver, MINGW_LD, binary, drivers};
use bald_test_support_cli_audit_oracle::options::operand_options;
use bald_test_support_cli_audit_runner::report::{Report, save};
use bald_test_support_cli_audit_runner::schedule::parallel;
use bald_test_support_cli_audit_runner::{Audit, Finding, Task, sha256_file};
use serde_json::json;

const USAGE: &str = "usage: bald-cli-audit DIRECTORY --work NEW_DIRECTORY [--driver NAME]... [--gnu-ld PATH] \
[--mingw-ld PATH] [--ownership-only] [--timeout SECONDS] [--jobs N]";

/// Roughly how many commands one operand task runs; the inventory is split
/// so no single driver's operands hold up the other workers.
const OPERAND_CHUNK: usize = 240;

struct Options {
    directory: PathBuf,
    work: PathBuf,
    drivers: Vec<String>,
    gnu_ld: PathBuf,
    mingw_ld: PathBuf,
    ownership_only: bool,
    timeout: Duration,
    jobs: usize,
}

fn parse() -> Result<Options> {
    let env_path = |name, default: &str| std::env::var_os(name).map_or_else(|| PathBuf::from(default), PathBuf::from);
    let mut options = Options {
        directory: PathBuf::new(),
        work: PathBuf::new(),
        drivers: Vec::new(),
        gnu_ld: env_path("BALD_REFERENCE_GNU_LD", "/opt/bald-test/binutils-2.44/bin/ld"),
        mingw_ld: env_path("BALD_REFERENCE_MINGW_LD", MINGW_LD),
        ownership_only: false,
        timeout: Duration::from_secs(15),
        jobs: std::thread::available_parallelism().map_or(1, usize::from),
    };
    let mut directory = None;
    let mut work = None;
    let mut args = std::env::args_os().skip(1);
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy().into_owned();
        let (name, inline) = match text.split_once('=') {
            Some((name, value)) if name.starts_with("--") => (name.to_owned(), Some(value.to_owned())),
            _ => (text.clone(), None),
        };
        let mut value = || -> Result<std::ffi::OsString> {
            match &inline {
                Some(value) => Ok(value.into()),
                None => args.next().with_context(|| format!("{name} needs a value\n{USAGE}")),
            }
        };
        match name.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            "--work" => work = Some(PathBuf::from(value()?)),
            "--driver" => options.drivers.push(value()?.to_string_lossy().into_owned()),
            "--gnu-ld" => options.gnu_ld = value()?.into(),
            "--mingw-ld" => options.mingw_ld = value()?.into(),
            "--ownership-only" => options.ownership_only = true,
            "--timeout" => {
                let seconds: f64 = value()?.to_string_lossy().parse().context("--timeout takes seconds")?;
                options.timeout = Duration::try_from_secs_f64(seconds).context("--timeout takes seconds")?;
            }
            "--jobs" => options.jobs = value()?.to_string_lossy().parse().context("--jobs takes a count")?,
            _ if name.starts_with('-') => bail!("unknown option {name}\n{USAGE}"),
            _ if directory.is_none() => directory = Some(PathBuf::from(arg)),
            _ => bail!("unexpected argument {text}\n{USAGE}"),
        }
    }
    options.directory = std::path::absolute(directory.context(USAGE)?)?;
    options.work = std::path::absolute(work.with_context(|| format!("--work is required\n{USAGE}"))?)?;
    Ok(options)
}

fn workspace_root() -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    root.canonicalize().unwrap_or(root)
}

fn find_on_path(program: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|directory| binary(&directory, program))
        .find(|path| path.is_file())
}

/// One task: a driver's contract, or a slice of its operand inventory.
enum Contract {
    Ownership,
    Links,
    Warnings,
    Operands(Vec<(String, usize)>),
    Compatibility,
    MingwModes,
    MachoModes,
    WasmMemory,
    Streams,
    Paths,
    Reproduction,
}

struct Job {
    driver: usize,
    name: String,
    contract: Contract,
}

/// The driver's tasks, in the order the serial runner checked them.
fn jobs(index: usize, driver: &Driver, inventory: Option<Vec<(String, usize)>>) -> Vec<Job> {
    let job = |name: &str, contract| Job { driver: index, name: name.to_owned(), contract };
    let mut jobs = vec![job("ownership", Contract::Ownership)];
    let Some(inventory) = inventory else { return jobs };
    jobs.push(job("links", Contract::Links));
    if !driver.warning.is_empty() {
        jobs.push(job("warnings", Contract::Warnings));
    }
    let mut chunk = Vec::new();
    let mut size = 0;
    for (option, count) in inventory {
        size += operands::invocations(count);
        chunk.push((option, count));
        if size >= OPERAND_CHUNK {
            jobs.push(job(&format!("operands-{}", jobs.len()), Contract::Operands(std::mem::take(&mut chunk))));
            size = 0;
        }
    }
    if !chunk.is_empty() {
        jobs.push(job(&format!("operands-{}", jobs.len()), Contract::Operands(chunk)));
    }
    let optional = [
        (compatibility::applies(driver.name), "compatibility", Contract::Compatibility),
        (mingw::applies(driver.name), "mingw-output-modes", Contract::MingwModes),
        (macho::applies(driver.name), "macho-output-modes", Contract::MachoModes),
        (wasm::applies(driver.name), "wasm-partial-memory", Contract::WasmMemory),
        (true, "format-and-stream", Contract::Streams),
        (true, "paths", Contract::Paths),
        (true, "reproduction-version", Contract::Reproduction),
    ];
    jobs.extend(optional.into_iter().filter(|(applies, ..)| *applies).map(|(_, name, contract)| job(name, contract)));
    jobs
}

/// Hard-link (or copy) the binaries a GNU driver reaches through argv[0].
fn stage_aliases(audit: &Audit, driver: &Driver) -> Result<()> {
    let alias = match driver.name {
        "elf-gnu" => "ld.bfd",
        "mingw-gnu" => "x86_64-w64-mingw32-ld.bfd",
        _ => return Ok(()),
    };
    for (frontend, package) in [("universal", "bald"), ("standalone", driver.package)] {
        let target = binary(&audit.work.join("drivers").join(frontend), alias);
        std::fs::create_dir_all(target.parent().context("alias has a parent")?)?;
        let source = binary(&audit.directory, package);
        if std::fs::hard_link(&source, &target).is_err() {
            std::fs::copy(&source, &target).with_context(|| format!("staging {}", target.display()))?;
        }
    }
    Ok(())
}

/// The driver's directory and its fixture object.
fn fixture(audit: &Audit, driver: &Driver, clang: &Path) -> Result<PathBuf> {
    let root = audit.work.join(driver.name);
    std::fs::create_dir(&root)?;
    stage_aliases(audit, driver)?;
    let source = root.join("entry.c");
    let obj = root.join("entry.o");
    std::fs::write(&source, "int entry(void) { return 42; }\n")?;
    let status = Command::new(clang)
        .arg(format!("--target={}", driver.target))
        .args(["-c", "-O1", "-fno-stack-protector"])
        .arg(&source)
        .arg("-o")
        .arg(&obj)
        .status()?;
    if !status.success() {
        bail!("clang failed to build the {} fixture", driver.name);
    }
    Ok(obj)
}

fn execute<'a>(
    audit: &'a Audit,
    driver: &'a Driver,
    job: &Job,
    obj: &Path,
    original: &str,
) -> Result<Task<'a>, String> {
    let root = audit.work.join(driver.name).join(&job.name);
    std::fs::create_dir(&root).map_err(|error| format!("{}: {error}", root.display()))?;
    let local = root.join("entry.o");
    std::fs::copy(obj, &local).map_err(|error| error.to_string())?;
    let mut task = Task::new(audit, driver);
    match &job.contract {
        Contract::Ownership => ownership::run(&mut task, &root, &local)?,
        Contract::Links => links::run(&mut task, &root, &local)?,
        Contract::Warnings => warnings::run(&mut task, &root, &local)?,
        Contract::Operands(options) => operands::run(&mut task, &root, options),
        Contract::Compatibility => compatibility::run(&mut task, &root, &local)?,
        Contract::MingwModes => mingw::run(&mut task, &root, &local)?,
        Contract::MachoModes => macho::run(&mut task, &root, &local)?,
        Contract::WasmMemory => wasm::run(&mut task, &root, &local)?,
        Contract::Streams => streams::run(&mut task, &root, &local)?,
        Contract::Paths => paths::run(&mut task, &root, &local)?,
        Contract::Reproduction => reproduction::run(&mut task, &root, &local)?,
    }
    if sha256_file(&local).map_err(|error| error.to_string())? != original {
        return Err(format!("{} corrupted the fixture", driver.name));
    }
    Ok(task)
}

fn run(options: &Options) -> Result<bool> {
    if options.work.starts_with(workspace_root()) {
        bail!("--work must be outside the checkout (reports and fixtures are bulk output)");
    }
    let canonical = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let mut selected = drivers(&canonical(&options.gnu_ld), &canonical(&options.mingw_ld));
    if !options.drivers.is_empty() {
        let unknown: Vec<_> = options.drivers.iter().filter(|name| !selected.iter().any(|d| d.name == *name)).collect();
        if !unknown.is_empty() {
            bail!("unknown drivers: {unknown:?}");
        }
        selected.retain(|driver| options.drivers.iter().any(|name| name == driver.name));
    }
    let mut binaries: Vec<PathBuf> = std::iter::once(binary(&options.directory, "bald"))
        .chain(selected.iter().map(|driver| binary(&options.directory, driver.package)))
        .collect();
    binaries.sort();
    binaries.dedup();
    for path in binaries.iter().chain(selected.iter().map(|driver| &driver.reference)) {
        if !path.is_file() {
            bail!("missing executable: {}", path.display());
        }
    }
    let clang = find_on_path("clang").context("clang is required for the four object-format fixtures")?;
    std::fs::create_dir_all(options.work.parent().context("--work has a parent")?)?;
    std::fs::create_dir(&options.work).with_context(|| format!("--work {} must be new", options.work.display()))?;
    let audit = Audit::new(options.directory.clone(), options.work.clone(), options.timeout);
    let mut hashes = BTreeMap::new();
    for path in &binaries {
        hashes.insert(path.to_string_lossy().into_owned(), sha256_file(path)?);
    }
    let mut references = serde_json::Map::new();
    for driver in &selected {
        let version = Command::new(&driver.reference).arg("--version").output()?;
        references.insert(
            driver.name.to_owned(),
            json!({"executable": driver.reference.to_string_lossy(), "version": String::from_utf8_lossy(&version.stdout).trim()}),
        );
    }
    let provenance = json!({"binaries": hashes, "references": references});
    let start = Instant::now();
    let schemas = workspace_root().join("crates/bald-driver-options/src");
    let mut fixtures = Vec::new();
    let mut all_jobs = Vec::new();
    for (index, driver) in selected.iter().enumerate() {
        let obj = fixture(&audit, driver, &clang)?;
        fixtures.push((sha256_file(&obj)?, obj));
        let inventory = if options.ownership_only {
            None
        } else {
            Some(operand_options(driver, &schemas).map_err(anyhow::Error::msg)?)
        };
        all_jobs.extend(jobs(index, driver, inventory));
    }
    let remaining: Vec<AtomicUsize> = (0..selected.len())
        .map(|index| AtomicUsize::new(all_jobs.iter().filter(|job| job.driver == index).count()))
        .collect();
    let counts: Vec<[AtomicUsize; 2]> = selected.iter().map(|_| [AtomicUsize::new(0), AtomicUsize::new(0)]).collect();
    let results = parallel(options.jobs, all_jobs.len(), &|index| {
        let job = &all_jobs[index];
        let driver = &selected[job.driver];
        let (original, obj) = &fixtures[job.driver];
        let task = execute(&audit, driver, job, obj, original)
            .map_err(|error| format!("{}/{}: {error}", driver.name, job.name))?;
        let [invocations, failures] = &counts[job.driver];
        invocations.fetch_add(task.invocations, Ordering::Relaxed);
        failures.fetch_add(task.findings.len(), Ordering::Relaxed);
        if remaining[job.driver].fetch_sub(1, Ordering::AcqRel) == 1 {
            println!(
                "{}: {} invocations, {} failed checks",
                driver.name,
                invocations.load(Ordering::Relaxed),
                failures.load(Ordering::Relaxed)
            );
        }
        Ok((task.invocations, task.checks, task.findings))
    });
    let mut invocations = 0;
    let mut checks = BTreeMap::new();
    let mut findings: Vec<Finding> = Vec::new();
    let mut errors = Vec::new();
    for result in results.into_iter().flatten() {
        match result {
            Ok((count, task_checks, task_findings)) => {
                invocations += count;
                for (contract, count) in task_checks {
                    *checks.entry(contract).or_default() += count;
                }
                findings.extend(task_findings);
            }
            Err(error) => errors.push(error),
        }
    }
    // Preserve evidence even when a fixture or tool failed to start.
    let report = Report {
        provenance,
        invocations,
        checks: &checks,
        seconds: start.elapsed().as_secs_f64(),
        findings: &findings,
    };
    println!("{}", save(&audit.work, &report)?);
    println!("Full report and reproductions: {}", audit.work.join("findings.json").display());
    if !errors.is_empty() {
        bail!("{}", errors.join("\n"));
    }
    Ok(!findings.is_empty())
}

fn main() -> ExitCode {
    match parse().and_then(|options| run(&options)) {
        Ok(false) => ExitCode::SUCCESS,
        Ok(true) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("bald-cli-audit: {error:#}");
            ExitCode::FAILURE
        }
    }
}
