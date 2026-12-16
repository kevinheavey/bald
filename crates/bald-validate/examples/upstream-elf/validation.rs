//! Run the independent validator before Clang removes temporary inputs.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::env;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;

fn check(validator: &OsStr, linker: &OsStr, args: &[OsString]) -> Result<Value> {
    let output = Command::new(validator)
        .args(["--json", "--invocation"])
        .arg(linker)
        .args(args)
        .output()
        .with_context(|| format!("running {validator:?}"))?;
    let report: Value = serde_json::from_slice(&output.stdout).with_context(|| {
        format!("invalid validator output ({}) {}", output.status, String::from_utf8_lossy(&output.stderr))
    })?;
    let code = output.status.code().context("validator terminated by signal")?;
    ensure!(
        report["schema"] == "bald.validate.v1"
            && report["mode"] == "invocation"
            && report["planned_links"] == 1
            && report["exit_code"] == code,
        "validator report disagrees with invocation or exit status ({})",
        output.status
    );
    match (code, report["status"].as_str()) {
        (0, Some("verified")) => {
            ensure!(report["verified_links"] == 1 && report["counts"].is_object(), "incomplete validator success");
        }
        (1, Some("contradiction")) | (2, Some("unsupported")) => {
            ensure!(report["first_failure"].is_string(), "validator omitted its diagnostic");
        }
        _ => anyhow::bail!("validator {} ({}): {}", report["status"], output.status, report["first_failure"]),
    }
    Ok(json!({"status": report["status"], "reason": report["first_failure"]}))
}

pub fn selected(
    path: &Path,
    linker: &OsStr,
    args: &[OsString],
    image: &[u8],
    hash: &[u8; 32],
) -> Result<Option<Value>> {
    let Some(validator) = env::var_os("UPSTREAM_VALIDATOR") else { return Ok(None) };
    let targets: Vec<PathBuf> = serde_json::from_str(&env::var("UPSTREAM_TARGETS")?)?;
    if !targets.iter().any(|target| target == path) {
        return Ok(None);
    }
    // Keep validation separate from the link exit code. Run upstream tests
    // even on contradictions and let the runner fail after writing the report.
    let mut result =
        check(&validator, linker, args).unwrap_or_else(|e| json!({"status": "error", "reason": format!("{e:#}")}));
    if result["status"] == "verified" && env::var_os("UPSTREAM_MUTATIONS").as_deref() == Some(OsStr::new("1")) {
        result["mutations"] = crate::mutations::run(linker, args, image, hash)
            .unwrap_or_else(|e| json!({"control": "error", "reason": format!("{e:#}")}));
    }
    Ok(Some(result))
}
