//! Check patched and relocated PE behaviour and the shape of the resulting images.
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{checked, root};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

#[derive(Debug, PartialEq, Deserialize)]
struct Behaviour {
    exit_code: Option<u32>,
    stdout: String,
    fault: Option<String>,
}

#[derive(Deserialize)]
struct Structure {
    machine: String,
    exports: Vec<String>,
    tls_callbacks: usize,
    subsystem: u32,
    entry_in_code: bool,
    imports: BTreeMap<String, BTreeSet<String>>,
    sections: Vec<(String, u32)>,
}

fn emulate<T: serde::de::DeserializeOwned>(image: &Path, limit: u64, mode: &str, relocate: bool) -> Result<T> {
    let mut cmd = Command::new("uv");
    cmd.args(["run", "--managed-python", "--script"])
        .arg(root().join("scripts/pe-emulate.py"))
        .arg(image)
        .arg(mode)
        .arg("--max-insns")
        .arg(limit.to_string());
    if relocate {
        cmd.arg("--relocate");
    }
    let output = checked(&mut cmd, 120, false)?;
    serde_json::from_slice(&output.stdout).with_context(|| format!("reading {mode} for {}", image.display()))
}

fn behaviour(image: &Path, limit: u64, relocate: bool) -> Result<Behaviour> {
    let mut result: Behaviour = emulate(image, limit, "--json", relocate)?;
    if let Some(fault) = &mut result.fault {
        *fault = fault.split_whitespace().filter(|w| !w.starts_with("0x")).collect::<Vec<_>>().join(" ");
    }
    Ok(result)
}

fn diff(expected: &Behaviour, actual: &Behaviour) -> String {
    let mut lines = vec![];
    if expected.exit_code != actual.exit_code {
        lines.push(format!("exit: scratch {:?}, incremental {:?}", expected.exit_code, actual.exit_code));
    }
    if expected.fault != actual.fault {
        lines.push(format!("fault: scratch {:?}, incremental {:?}", expected.fault, actual.fault));
    }
    let mut left = expected.stdout.lines();
    let mut right = actual.stdout.lines();
    for i in 1.. {
        let a = left.next();
        let b = right.next();
        if lines.len() >= 20 || a.is_none() && b.is_none() {
            break;
        }
        if a != b {
            lines.push(format!(
                "line {i}: scratch {:?}, incremental {:?}",
                a.unwrap_or("<none>"),
                b.unwrap_or("<none>")
            ));
        }
    }
    lines.join("\n")
}

fn shape(live: &Structure, scratch: &Structure, verdict: &str, problems: &mut Vec<String>) {
    // Patches can retain unreferenced imports and sections.
    for (dll, names) in &scratch.imports {
        for name in names {
            if !live.imports.get(dll).is_some_and(|set| set.contains(name)) {
                problems.push(format!("missing import {dll}:{name}"));
            }
        }
    }
    if verdict == "full" && live.imports != scratch.imports {
        problems.push(format!("imports differ: {:?} != {:?}", live.imports, scratch.imports));
    }
    macro_rules! compare {
        ($field:ident) => {
            if live.$field != scratch.$field {
                problems.push(format!("{} differs: {:?} != {:?}", stringify!($field), live.$field, scratch.$field));
            }
        };
    }
    compare!(machine);
    compare!(exports);
    compare!(tls_callbacks);
    compare!(subsystem);
    compare!(entry_in_code);
    for (name, _) in &scratch.sections {
        if !live.sections.iter().any(|s| &s.0 == name) {
            problems.push(format!("missing section {name}"));
        }
    }
}
pub fn check(live: &Path, scratch: &Path, verdict: &str, limit: u64) -> Result<()> {
    let want = behaviour(scratch, limit, false)?;
    ensure!(want.fault.is_none(), "the scratch link faults (a generator or emulator gap): {:?}", want.fault);
    let mut problems = vec![];
    let got = behaviour(live, limit, false)?;
    let moved = behaviour(live, limit, true)?;
    if got != want {
        problems.push(format!("behaviour differs:\n{}", diff(&want, &got)));
    } else if moved != want {
        problems.push(format!("relocated behaviour differs:\n{}", diff(&want, &moved)));
    }
    shape(
        &emulate(live, limit, "--structure", false)?,
        &emulate(scratch, limit, "--structure", false)?,
        verdict,
        &mut problems,
    );
    ensure!(problems.is_empty(), "after a {verdict} link: {}", problems.join("\n"));
    Ok(())
}
