//! The whole small warning-policy state space, repeated toggles included,
//! against the reference linker.

use std::path::Path;

use bald_test_support_cli_audit_oracle::repr::{Repr, py_list};
use bald_test_support_cli_audit_oracle::text::Profile;
use bald_test_support_cli_audit_runner::{Args, FRONTENDS, SENTINEL, Task, joined, read_bytes, transport, write};

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    if driver.warning.is_empty() {
        return Ok(());
    }
    let mut switches = vec![&driver.fatal];
    if !driver.nonfatal.is_empty() {
        switches.push(&driver.nonfatal);
    }
    if !driver.quiet.is_empty() {
        switches.push(&driver.quiet);
    }
    let mut sequences: Vec<Vec<&Vec<&str>>> = vec![vec![]];
    sequences.extend(switches.iter().map(|&switch| vec![switch]));
    for &first in &switches {
        for &second in &switches {
            sequences.push(vec![first, second]);
        }
    }
    let out = root.join("linked-output");
    for sequence in &sequences {
        for warning_first in [false, true] {
            let policy: Vec<&str> = sequence.iter().flat_map(|switch| switch.iter().copied()).collect();
            let flags: Vec<&str> = if warning_first {
                driver.warning.iter().copied().chain(policy.iter().copied()).collect()
            } else {
                policy.iter().copied().chain(driver.warning.iter().copied()).collect()
            };
            let args = Args::default().args(&driver.flags).arg(obj).args(&flags);
            let args = if driver.name == "coff" { args.arg(joined("/out:", &out)) } else { args.arg("-o").arg(&out) };
            let reference = task.invoke(task.reference().args(&args.0), root, false);
            task.health(&format!("{}/reference", py_list(&flags)), &reference);
            let quiet_extension = driver.name == "wasm" && sequence.contains(&&driver.quiet);
            let expected =
                if quiet_extension { Profile { success: true, warnings: 0, errors: 0 } } else { reference.profile() };
            for (frontend, response) in FRONTENDS {
                write(&out, SENTINEL);
                let mut p = task.invoke(task.bald(frontend, false).args(&args.0), root, response);
                let case = format!("{}/{frontend}/{}", py_list(&flags), transport(response));
                task.health(&case, &p);
                if !quiet_extension {
                    p.reference = Some(Box::new(reference.clone()));
                }
                let actual = p.profile();
                let contract = if quiet_extension { "shared-warning-policy" } else { "reference-warning-policy" };
                let detail = format!(
                    "reference profile [success,warnings,errors]: {}; Bald: {}",
                    expected.repr(),
                    actual.repr()
                );
                task.check(actual == expected, contract, &case, &p, &detail);
                let kept = match read_bytes(&out) {
                    Some(image) => image == SENTINEL,
                    None => driver.name != "wasm",
                };
                task.check(p.ok() || kept, "failed-link-does-not-publish-image", &case, &p, "");
            }
        }
    }
    Ok(())
}
