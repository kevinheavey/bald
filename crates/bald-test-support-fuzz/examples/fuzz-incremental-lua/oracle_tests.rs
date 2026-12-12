use super::{Workload, compare_step};
use anyhow::Result;
use std::fs;

struct Cycle<'a> {
    stderr: String,
    equal: bool,
    outcomes: [(Option<i32>, &'a str); 2],
}

fn cycle(route: &str, equal: bool) -> Cycle<'static> {
    Cycle { stderr: format!("bald: {route}-link: 0.1 ms"), equal, outcomes: [(Some(0), "same workload\n"); 2] }
}

fn simulate(cycles: &[Cycle<'_>]) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let mut replaced = false;
    for (step, cycle) in cycles.iter().enumerate() {
        fs::write(dir.join("inc"), "retained layout")?;
        fs::write(dir.join("cold"), if cycle.equal { "retained layout" } else { "scratch layout" })?;
        let mut runs = Vec::new();
        let result = compare_step(dir, step, &cycle.stderr, &mut replaced, |name| {
            let (code, text) = cycle.outcomes[runs.len()];
            runs.push(name.to_owned());
            Ok(Workload { code, stdout: text.as_bytes().to_owned(), stderr: vec![] })
        });
        assert_eq!(runs, ["inc", "cold"]);
        result?;
    }
    Ok(())
}

#[test]
fn replace_then_patch_allows_relocated_bytes_until_a_new_full_link() {
    simulate(&[cycle("replace", false), cycle("patch", false)]).unwrap();
    simulate(&["replace", "null", "patch", "null", "patch"].map(|route| cycle(route, false))).unwrap();
    let error =
        simulate(&[cycle("replace", false), cycle("full", true), cycle("patch", false)]).unwrap_err().to_string();
    assert!(error.contains("step 2") && error.contains("not byte-identical"));
}

#[test]
fn fresh_patch_requires_exact_bytes_and_reads_the_untruncated_route() {
    let mut patch = cycle("patch", false);
    let error = simulate(std::slice::from_ref(&patch)).unwrap_err();
    assert!(error.to_string().contains("not byte-identical"));
    patch.stderr = format!("bald: incremental re-place declined: {}\nbald: patch-link: 0.1 ms", "x".repeat(300));
    assert!(simulate(&[patch]).unwrap_err().to_string().contains("not byte-identical"));
    simulate(&[cycle("patch", true)]).unwrap();
}

#[test]
fn a_failed_or_different_runtime_is_a_finding_even_after_replacement() {
    for statuses in [[Some(1); 2], [None; 2], [Some(139); 2], [Some(1), Some(0)], [Some(0), Some(1)]] {
        let mut bad = cycle("patch", true);
        bad.outcomes = statuses.map(|code| (code, "same"));
        assert!(simulate(&[bad]).unwrap_err().to_string().contains("programs failed"));
    }
    let mut different = cycle("patch", false);
    different.outcomes = [(Some(0), "cached"), (Some(0), "scratch")];
    let error = simulate(&[cycle("replace", false), different]).unwrap_err();
    assert!(error.to_string().contains("programs differ"));
}
