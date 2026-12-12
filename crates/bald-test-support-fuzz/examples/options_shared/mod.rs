//! Reusable, per-target fixtures and observations for option and script tests.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, checked, ensure_candidate, finding, run};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

/// The campaign directory outlives each case. Build once per architecture
/// in the first case, then keep those inputs alongside all subsequent cases.
pub fn fixtures(c: &Case, build: fn(&Case) -> Result<()>) -> Result<PathBuf> {
    let path = c.dir.parent().unwrap().join(format!("fixtures-{}", c.target.name));
    if !path.is_dir() {
        build(c)?;
        fs::create_dir(&path)?;
        for entry in c.dir.read_dir()? {
            let entry = entry?;
            fs::rename(entry.path(), path.join(entry.file_name()))?;
        }
    }
    Ok(path)
}

pub fn loader(c: &Case, source: &str) -> Result<()> {
    c.write("loader.c", source)?;
    checked(c.cmd(c.target.cc()).args(["-O2", "-o", "loader", "loader.c", "-ldl"]), 10, false)?;
    Ok(())
}

pub fn symbols(c: &Case, file: &str, dynamic: bool, candidate: bool) -> Result<BTreeMap<String, String>> {
    let mut cmd = c.cmd(c.target.tool("nm"));
    if dynamic {
        cmd.arg("-D");
    }
    let result = checked(cmd.args(["--defined-only", "--format=posix", file]), 10, candidate)?;
    Ok(String::from_utf8_lossy(&result.stdout)
        .lines()
        .filter_map(|line| {
            let decorated = line.split_whitespace().next()?;
            let base = decorated.split('@').next()?;
            Some((base.to_owned(), decorated.to_owned()))
        })
        .collect())
}

pub fn check_programs(c: &Case, reference: &str, candidate: &str, expected: Option<u64>) -> Result<()> {
    let reported = |file: &str, is_bald: bool| -> Result<u64> {
        let result = run(&mut c.program(file), 10).map_err(|e| if is_bald { finding(format!("{e:#}")) } else { e })?;
        let ok = result.status.code() == Some(42) && result.stdout.len() == 8;
        if is_bald {
            ensure_candidate(ok, format!("{file} failed: {result:?}"))?;
        }
        ensure!(ok, "{file} failed: {result:?}");
        Ok(u64::from_le_bytes(result.stdout.try_into().unwrap()))
    };
    let value = reported(reference, false)?;
    if let Some(expected) = expected {
        ensure!(value == expected, "reference program returned {value}, expected {expected}");
    }
    let actual = reported(candidate, true)?;
    ensure_candidate(value == actual, format!("{} program returned {value}, Bald returned {actual}", c.mode))
}
