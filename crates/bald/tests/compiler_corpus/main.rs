//! Explicitly opt in with --corpus PATH. No network or test inputs are needed
//! to list the generated catalog. See scripts/README.md for the update process.
mod gcc;
mod llvm;
mod oracle;

use anyhow::{Context, Result, bail, ensure};
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde::Deserialize;
use std::{
    collections::HashSet,
    env,
    fs::File,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
};

#[derive(Deserialize)]
struct Defaults {
    sources: String,
    c: Vec<String>,
    other: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: String,
    suite: String,
    action: String,
    ignore: Option<String>,
    #[serde(default)]
    expect: oracle::Expectation,
    #[serde(default)]
    args: Vec<Vec<String>>,
    #[serde(default)]
    extra: Vec<String>,
    #[serde(default)]
    link: Vec<String>,
    #[serde(default)]
    gnu: bool,
    #[serde(default)]
    archive: bool,
    timeout: Option<u32>,
}

#[derive(Default)]
struct Options {
    corpus: Option<PathBuf>,
    list: bool,
    all: bool,
    ignored: bool,
    exact: bool,
    filter: Vec<String>,
    skip: Vec<String>,
    suite: Option<String>,
    clang: bool,
    opt: Option<String>,
    gc: bool,
    jobs: usize,
    timeout: u32,
    keep: bool,
    /// `--format terse`: list names only, as libtest does (nextest reads it).
    terse: bool,
}

impl Options {
    fn parse() -> Result<Self> {
        let mut opts = Self { jobs: 4, timeout: 240, ..Self::default() };
        let mut args = env::args().skip(1);
        while let Some(arg) = args.next() {
            let (key, inline) = arg
                .split_once('=')
                .filter(|(key, _)| key.starts_with("--"))
                .map_or((arg.as_str(), None), |(key, value)| (key, Some(value)));
            let mut value =
                || inline.map(str::to_owned).or_else(|| args.next()).with_context(|| format!("{key} needs a value"));
            match key {
                "--corpus" => opts.corpus = Some(value()?.into()),
                "--list" => opts.list = true,
                "--exact" => opts.exact = true,
                "--skip" => opts.skip.push(value()?),
                "--ignored" => opts.ignored = true,
                "--include-ignored" => opts.all = true,
                "--suite" => opts.suite = Some(value()?),
                "--clang" => opts.clang = true,
                "--gc" => opts.gc = true,
                "--keep" => opts.keep = true,
                "--opt" => {
                    let opt = value()?;
                    ensure!(matches!(opt.as_str(), "0" | "1" | "2" | "3" | "s"), "invalid optimization level");
                    opts.opt = Some(format!("-O{opt}"));
                }
                "--test-threads" => opts.jobs = value()?.parse()?,
                "--timeout" => opts.timeout = value()?.parse()?,
                "--format" => {
                    let format = value()?;
                    ensure!(matches!(format.as_str(), "pretty" | "terse"), "expected pretty or terse");
                    opts.terse = format == "terse";
                }
                "--color" => {
                    value()?;
                }
                "--nocapture" | "--no-capture" | "--show-output" | "--quiet" | "-q" | "--test" => (),
                "--help" | "-h" => {
                    println!(
                        "compiler_corpus [FILTER ...] [--list | --corpus FILE] [--exact] [--skip FILTER]
    [--suite torture|dg|compat|lto|llvm] [--ignored | --include-ignored]
    [--clang] [--opt 0|1|2|3|s] [--gc] [--test-threads N] [--timeout SECONDS] [--keep]"
                    );
                    std::process::exit(0);
                }
                _ if arg.starts_with('-') => bail!("unknown argument {arg}"),
                _ => opts.filter.push(arg),
            }
        }
        ensure!(opts.timeout > 0 && opts.jobs > 0, "timeout and thread count must be positive");
        ensure!(!(opts.all && opts.ignored), "choose --include-ignored or --ignored");
        Ok(opts)
    }

    fn selected(&self, case: &Case) -> bool {
        let matches = |filter: &String| if self.exact { case.name == *filter } else { case.name.contains(filter) };
        self.suite.as_ref().is_none_or(|s| s == &case.suite)
            && (self.filter.is_empty() || self.filter.iter().any(matches))
            && !self.skip.iter().any(matches)
            && (!self.ignored || case.ignore.is_some())
    }
}

// Keep an unavailable or unstable reference distinct from a Bald regression.
// Either fails the regression run so a broken toolchain cannot turn it green.
#[derive(Debug)]
struct Unqualified;

impl std::fmt::Display for Unqualified {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("no valid reference")
    }
}

struct Run {
    opts: Options,
    defaults: Defaults,
    work: PathBuf,
    bald_bfd: PathBuf,
    bald_lld: PathBuf,
    lld: PathBuf,
}

fn unpack(archive: &Path, sources: &str, work: &Path, gcc: bool, llvm: bool) -> Result<()> {
    let pin: serde_json::Value =
        serde_json::from_str(include_str!("../../../../scripts/fixtures/compiler-corpus/sources.json"))?;
    ensure!(pin["key"] == sources, "source and test catalog revisions disagree");
    let archive = archive.canonicalize().with_context(|| format!("missing {}", archive.display()))?;
    let digest = Command::new("sha256sum").arg(&archive).output()?;
    ensure!(
        digest.status.success()
            && String::from_utf8_lossy(&digest.stdout).split_whitespace().next() == pin["parts"][0]["sha256"].as_str(),
        "compiler corpus checksum mismatch"
    );
    let mut tar = Command::new("tar");
    tar.arg("-xf").arg(archive).arg("SOURCES.txt");
    if gcc {
        tar.arg("gcc");
    }
    if llvm {
        tar.arg("llvm");
    }
    let status = tar.current_dir(work).status()?;
    ensure!(status.success(), "corpus extraction failed: {status}");
    Ok(())
}

// GNU timeout supervises the compiler/linker descendants too. Each invocation
// gets its own log so the diagnostic for a failed step survives a parallel run.
fn logged(dir: &Path, step: &str, cmd: &mut Command, seconds: u32) -> Result<ExitStatus> {
    let path = dir.join(format!("{step}.log"));
    let log = File::create(&path)?;
    let mut timed = Command::new("timeout");
    timed.args(["-k", "5", &seconds.to_string()]).arg(cmd.get_program()).args(cmd.get_args());
    for (k, v) in cmd.get_envs() {
        if let Some(v) = v {
            timed.env(k, v);
        }
    }
    let status = timed
        .current_dir(dir)
        .env("LC_ALL", "C")
        .env("BALD_CACHE", "0")
        .env("RAYON_NUM_THREADS", "1")
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log)
        .status()
        .with_context(|| format!("starting {cmd:?}"))?;
    Ok(status)
}

fn invoke(dir: &Path, step: &str, cmd: &mut Command, seconds: u32) -> Result<()> {
    let status = logged(dir, step, cmd, seconds)?;
    let path = dir.join(format!("{step}.log"));
    ensure!(status.success(), "{step} {status} ({}): {cmd:?}", path.display());
    Ok(())
}

// Each job waits for subprocesses. Use bounded scoped workers and let each
// take another case as soon as its last compiler or linker exits.
fn collect_failures<T: Sync, E: Send>(items: &[T], jobs: usize, run: impl Fn(&T) -> Option<E> + Sync) -> Vec<E> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..jobs.min(items.len()))
            .map(|_| {
                scope.spawn(|| {
                    let mut errors = Vec::new();
                    while let Some(item) = items.get(next.fetch_add(1, Ordering::Relaxed)) {
                        errors.extend(run(item));
                    }
                    errors
                })
            })
            .collect();
        workers.into_iter().flat_map(|worker| worker.join().unwrap()).collect()
    })
}

fn main() -> Result<()> {
    let opts = Options::parse()?;
    if !opts.list && opts.corpus.is_none() {
        println!("compiler corpus disabled, pass --corpus FILE to run or --list to inspect");
        return Ok(());
    }
    let mut lines = include_str!("cases.jsonl").lines();
    let defaults: Defaults = serde_json::from_str(lines.next().context("empty catalog")?)?;
    let cases = lines.map(serde_json::from_str).collect::<serde_json::Result<Vec<Case>>>()?;
    let mut seen = HashSet::new();
    ensure!(cases.iter().all(|case| seen.insert(&case.name)), "duplicate corpus case");
    let selected: Vec<_> = cases.iter().filter(|case| opts.selected(case)).collect();
    ensure!(!selected.is_empty(), "no matching compiler cases");
    if opts.list {
        for case in &selected {
            println!("{}: test", case.name);
        }
        if !opts.terse {
            println!("\n{} tests, 0 benchmarks", selected.len());
        }
        return Ok(());
    }
    ensure!(cfg!(all(target_os = "linux", target_arch = "x86_64")), "requires x86-64 Linux");
    let mut ignored = 0;
    let mut runnable = Vec::new();
    for case in selected {
        if let Some(reason) = &case.ignore
            && !opts.ignored
            && !opts.all
        {
            ignored += 1;
            println!("test {} ... ignored, {reason}", case.name);
        } else {
            runnable.push(case);
        }
    }
    ensure!(!runnable.is_empty(), "all selected cases ignored, use --include-ignored");
    let temp = tempfile::Builder::new().prefix("bald-compiler-").tempdir()?;
    let work = temp.path().canonicalize()?;
    let (llvm_cases, gcc_cases): (Vec<_>, Vec<_>) = runnable.iter().copied().partition(|case| case.suite == "llvm");
    unpack(opts.corpus.as_ref().unwrap(), &defaults.sources, &work, !gcc_cases.is_empty(), !llvm_cases.is_empty())?;
    // Bald dispatches by argv[0]. Keep both names for mixed GCC batches.
    let bald_bfd = work.join("ld.bfd");
    let bald_lld = work.join("ld.lld");
    for name in [&bald_bfd, &bald_lld] {
        bald_test_support_base::fs::make_file_link(env!("CARGO_BIN_EXE_bald"), name)?;
    }
    let run = Run { opts, defaults, work, bald_bfd, bald_lld, lld: reference_lld_path(Flavor::LdLld) };
    println!("running {} tests in {}", runnable.len(), run.work.display());
    if !gcc_cases.is_empty() {
        gcc::prepare(&run.work)?;
    }
    let mut failures = collect_failures(&gcc_cases, run.opts.jobs, |case| report(case, gcc::test(&run, case)));
    if !llvm_cases.is_empty() {
        match llvm::batch(&run, &llvm_cases) {
            Ok(mut results) => {
                for case in llvm_cases {
                    let result =
                        results.remove(&case.name).unwrap_or_else(|| Err(anyhow::anyhow!("missing LLVM result")));
                    failures.extend(report(case, result));
                }
            }
            Err(error) => {
                eprintln!("LLVM suite failed, logs in {}", temp.keep().display());
                return Err(error);
            }
        }
    }
    let unqualified = failures.iter().filter(|(_, missing)| *missing).count();
    println!(
        "{} passed, {} failed, {unqualified} unqualified, {ignored} ignored",
        runnable.len() - failures.len(),
        failures.len() - unqualified
    );
    if run.opts.keep || !failures.is_empty() {
        println!("retained {}", temp.keep().display());
    }
    if !failures.is_empty() {
        let names: Vec<_> = failures.into_iter().map(|(name, _)| name).collect();
        bail!("unsuccessful compiler cases:\n{}", names.join("\n"));
    }
    Ok(())
}

fn report(case: &Case, result: Result<()>) -> Option<(String, bool)> {
    match result {
        Ok(()) => {
            println!("test {} ... ok", case.name);
            None
        }
        Err(err) => {
            let missing = err.is::<Unqualified>();
            let status = if missing { "UNQUALIFIED" } else { "FAILED" };
            eprintln!("test {} ... {status}: {err:#}", case.name);
            Some((case.name.clone(), missing))
        }
    }
}
