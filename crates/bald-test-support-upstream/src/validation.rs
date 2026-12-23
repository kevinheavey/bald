//! Compare a linked program in Lean before Clang removes temporary inputs.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::env;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;

/// `LinkReferenceCompare` with the options for the link that it plans itself.
pub struct Checker<'a> {
    tool: &'a OsStr,
    args: &'a [OsString],
}

impl Checker<'_> {
    /// The verdict, and what the checker says about a right file.
    fn check(&self, image: &Path) -> Result<(Value, String)> {
        let mut command = Command::new(self.tool);
        // Bald follows LLD under its own name.
        let output = command.arg(image).arg("--flavor=ld.lld").args(self.args).output();
        let output = output.with_context(|| format!("running {:?}", self.tool))?;
        let log = String::from_utf8_lossy(&output.stderr);
        let status = match output.status.code() {
            Some(0) if output.stdout.starts_with(b"Compared ") => {
                return Ok((json!({"status": "verified"}), String::from_utf8(output.stdout)?));
            }
            Some(1) => "contradiction",
            Some(2) => "unsupported",
            _ => anyhow::bail!("unexpected result ({}) {log}", output.status),
        };
        let reason = log.trim_end().strip_prefix("link-reference: ").context("no reason for the verdict")?;
        Ok((json!({"status": status, "reason": reason}), String::new()))
    }

    /// Compare several files with one plan. Without agreement, say how each file is wrong.
    pub fn each(&self, images: &[PathBuf]) -> Result<Vec<Option<String>>> {
        let mut command = Command::new(self.tool);
        command.arg("--each").args(images).args(["--", "--flavor=ld.lld"]).args(self.args);
        let output = command.output()?;
        ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let rows = String::from_utf8(output.stdout)?;
        let rows = rows.lines().map(|row| match row.split_once(' ') {
            Some(("same", _)) => Ok(None),
            Some(("refused", why)) => {
                Ok(Some(why.strip_prefix("link-reference: ").context("no reason for the verdict")?.to_owned()))
            }
            _ => anyhow::bail!("unexpected verdict {row}"),
        });
        let rows = rows.collect::<Result<Vec<_>>>()?;
        ensure!(rows.len() == images.len(), "{} verdicts for {} files", rows.len(), images.len());
        Ok(rows)
    }
}

pub fn selected(path: &Path, args: &[OsString], image: &[u8], hash: &[u8; 32]) -> Result<Option<Value>> {
    let Some(tool) = env::var_os("UPSTREAM_VALIDATOR") else { return Ok(None) };
    let targets: Vec<PathBuf> = serde_json::from_str(&env::var("UPSTREAM_TARGETS")?)?;
    if !targets.iter().any(|target| target == path) {
        return Ok(None);
    }
    let checker = Checker { tool: &tool, args };
    // Keep validation separate from the link exit code. Run upstream tests
    // even on contradictions and let the runner fail after writing the report.
    let (mut result, report) =
        checker.check(path).unwrap_or_else(|e| (json!({"status": "error", "reason": format!("{e:#}")}), String::new()));
    if result["status"] == "verified" && env::var_os("UPSTREAM_MUTATIONS").as_deref() == Some(OsStr::new("1")) {
        result["mutations"] = crate::mutations::run(&checker, image, hash, &report)
            .unwrap_or_else(|e| json!({"control": "error", "reason": format!("{e:#}")}));
    }
    Ok(Some(result))
}
