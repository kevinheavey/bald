//! Cargo refuses `test -p` for registry crates with dev-dependencies.
//! A self-contained unit-test harness can still be built with rustc
//! using the exact library graph, if it needs no additional packages.
use crate::{
    emit,
    graph::{Package, TARGET, ident},
    resolve::configure_cargo,
    save_json,
};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::{collections::BTreeSet, path::Path, process::Command};

fn names<'a>(tests: impl Iterator<Item = &'a str>) -> Result<BTreeSet<String>> {
    let mut result = BTreeSet::new();
    for test in tests {
        ensure!(!test.is_empty() && result.insert(test.to_owned()), "duplicate or empty test name {test}");
    }
    ensure!(!result.is_empty(), "no executed tests recorded");
    Ok(result)
}

pub fn compare(root: &Path, label: &str, name: &str, p: &Package, output: &Path) -> Result<()> {
    let id = ident(name);
    let temp = tempfile::tempdir()?;
    let exe = temp.path().join("tests");
    let before = emit::hash(&p.src)?;
    let mut cmd = Command::new("rustc");
    configure_cargo(&mut cmd, p);
    cmd.args(["--target", TARGET, "--crate-name", &id, "--edition", &p.edition, "--test"]);
    if p.profile["opt_level"] == "3" {
        cmd.arg("-O");
    }
    let built = cmd.arg(p.src.join("lib.rs")).arg("-o").arg(&exe).status()?;
    ensure!(built.success(), "registry tests need additional build inputs");
    let result = Command::new(&exe).current_dir(temp.path()).args(["--test-threads=1", "--format=pretty"]).output()?;
    ensure!(result.status.success(), "registry Rust tests failed: {}", String::from_utf8_lossy(&result.stdout));
    let text = String::from_utf8(result.stdout)?;
    let rust = names(text.lines().filter_map(|l| l.strip_prefix("test ")?.strip_suffix(" ... ok")))?;
    let path = root.join("bazel-testlogs").join(label.trim_start_matches("//")).join("check/test.log");
    let log = std::fs::read_to_string(&path).context("reading Rattle test cases")?;
    let prefix = format!("{id}::");
    let rattle = names(log.lines().filter_map(|l| l.strip_prefix("ok ")?.trim_start().strip_prefix(&prefix)))?;
    let same = before == emit::hash(&p.src)? && rust == rattle;
    save_json(
        &output.join("registry-tests.json"),
        &json!({
            "package":p.package_id,"features":p.features,"tests_from_library_graph":true,
            "rust":rust,"rattle":rattle,"matched":same,"sha256":before,"label":label
        }),
    )?;
    ensure!(same, "changed registry source or different successful cases: Rust={rust:?} Rattle={rattle:?}");
    println!("Matched {} upstream Rust and Rattle unit tests for {name}", rust.len());
    Ok(())
}
