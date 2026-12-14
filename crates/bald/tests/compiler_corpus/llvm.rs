//! CMake and lit are suite-wide tools. Build once for the exact selected
//! targets, then replay the captured Clang commands on the same object files.
use super::{Case, Run, Unqualified, invoke, logged};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{
    collections::HashMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

type Results = HashMap<String, Result<()>>;

fn configure(run: &Run) -> Result<PathBuf> {
    let build = run.work.join("build");
    let launcher = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/compiler_llvm_link.py").canonicalize()?;
    let mut cmake = Command::new("cmake");
    cmake.args([
        "-G",
        "Ninja",
        "-S",
        "llvm",
        "-B",
        "build",
        "-DCMAKE_C_COMPILER=clang",
        "-DCMAKE_CXX_COMPILER=clang++",
        "-DCMAKE_BUILD_TYPE=Release",
        "-DTEST_SUITE_SUBDIRS=SingleSource;MultiSource",
        "-DTEST_SUITE_RUN_TYPE=train",
        "-DTEST_SUITE_BENCHMARKING_ONLY=OFF",
        "-DTEST_SUITE_COLLECT_CODE_SIZE=OFF",
        "-DTEST_SUITE_COLLECT_COMPILE_TIME=OFF",
        "-DTEST_SUITE_PROFILE_USE=OFF",
    ]);
    let opt = run.opts.opt.as_deref().unwrap_or("-O1");
    for lang in ["C", "CXX"] {
        cmake
            .arg(format!("-DCMAKE_{lang}_LINKER_LAUNCHER=python3;{};{}", launcher.display(), run.lld.display()))
            .arg(format!("-DCMAKE_{lang}_FLAGS_RELEASE={opt}"));
        if run.opts.gc {
            cmake.arg(format!("-DTEST_SUITE_EXTRA_{lang}_FLAGS=-ffunction-sections -fdata-sections"));
        }
    }
    if run.opts.gc {
        cmake.arg("-DTEST_SUITE_EXTRA_EXE_LINKER_FLAGS=-Wl,--gc-sections");
    }
    invoke(&run.work, "configure", &mut cmake, 300)?;
    Ok(build)
}

#[derive(Deserialize)]
struct Record {
    driver: PathBuf,
    cwd: PathBuf,
    args: Vec<String>,
}

fn replay(run: &Run, build: &Path, name: &str) -> Result<()> {
    let app = build.join(name);
    let record: Record = serde_json::from_slice(&fs::read(build.join(format!("{name}.link.json")))?)?;
    let output = record.args.windows(2).find(|a| a[0] == "-o").context("missing output")?;
    ensure!(record.cwd.join(&output[1]) == app, "unexpected CMake link output");
    fs::rename(&app, build.join(format!("{name}.reference")))?;
    let mut cmd = Command::new(record.driver);
    cmd.arg(format!("--ld-path={}", run.bald_lld.display())).arg("-Wl,--no-fork,--threads=1").args(record.args);
    invoke(&record.cwd, &format!("{}.bald", app.display()), &mut cmd, 120)?;
    ensure!(app.is_file(), "no executable from Bald");
    Ok(())
}

#[derive(Deserialize)]
struct Lit {
    tests: Vec<Row>,
}

#[derive(Deserialize)]
struct Row {
    name: String,
    code: String,
}

// Both lit and ninja exit 1 for individual failures. Still report every
// completed case, but never let a missing result count as a passing test.
fn batch_command(build: &Path, step: &str, cmd: &mut Command) -> Result<()> {
    let status = logged(build, step, cmd, 14400)?;
    ensure!(matches!(status.code(), Some(0 | 1)), "{step} {status}, see {step}.log");
    Ok(())
}

fn lit(run: &Run, build: &Path, names: &[&str], side: &str, results: &mut Results) -> Result<()> {
    if names.is_empty() {
        return Ok(());
    }
    let step = format!("{side}-lit");
    let report = build.join(format!("{step}.json"));
    let mut cmd = Command::new("lit");
    cmd.arg("-j")
        .arg(run.opts.jobs.to_string())
        .arg("--timeout")
        .arg(run.opts.timeout.to_string())
        .arg("-o")
        .arg(&report)
        .args(names.iter().map(|n| format!("{n}.test")));
    batch_command(build, &step, &mut cmd)?;
    let rows: Lit = serde_json::from_slice(&fs::read(&report)?)?;
    let mut codes = HashMap::new();
    for row in rows.tests {
        // Ignore run metrics named '...test:run0-...'.
        if let Some(path) = row.name.strip_suffix(".test") {
            let (_, name) = path.split_once(" :: ").context("invalid lit name")?;
            ensure!(codes.insert(name.to_owned(), row.code).is_none(), "duplicate lit result {name}");
        }
    }
    ensure!(codes.len() == names.len(), "lit returned the wrong number of cases");
    for &name in names {
        let code = codes.remove(name).with_context(|| format!("missing lit result {name}"))?;
        if code != "PASS" {
            let failure = Err(anyhow::anyhow!("{side}: {code}, see {}", report.display()));
            results.insert(name.to_owned(), if side == "reference" { failure.context(Unqualified) } else { failure });
        }
    }
    Ok(())
}

pub(super) fn batch(run: &Run, cases: &[&Case]) -> Result<Results> {
    let build = configure(run)?;
    println!("building {} LLVM targets", cases.len());
    let mut ninja = Command::new("ninja");
    ninja.arg("-j").arg(run.opts.jobs.to_string()).args(["-k", "0"]).args(cases.iter().map(|case| &case.name));
    batch_command(&build, "ninja", &mut ninja)?;
    let mut results = Results::new();
    let mut names = Vec::new();
    for case in cases {
        let name = &case.name;
        if build.join(name).is_file() && build.join(format!("{name}.link.json")).is_file() {
            names.push(name.as_str());
        } else {
            results.insert(
                name.clone(),
                Err(anyhow::anyhow!("reference build failed, see ninja.log")).context(Unqualified),
            );
        }
    }
    lit(run, &build, &names, "reference", &mut results)?;
    names.retain(|name| !results.contains_key(*name));
    results.extend(super::collect_failures(&names, run.opts.jobs, |&name| {
        replay(run, &build, name).err().map(|err| (name.to_owned(), Err(err)))
    }));
    names.retain(|name| !results.contains_key(*name));
    lit(run, &build, &names, "bald", &mut results)?;
    for name in names {
        results.entry(name.to_owned()).or_insert(Ok(()));
    }
    Ok(results)
}
