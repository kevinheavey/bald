//! `findings.json` and `summary.txt` in the work directory.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::Path;

use bald_test_support_cli_audit_oracle::repr::shlex_quote;
use serde_json::{Value, json};

use crate::{Exit, Finding, Invocation};

fn lossy(value: &OsString) -> String {
    value.to_string_lossy().into_owned()
}

fn invocation(result: &Invocation) -> serde_json::Map<String, Value> {
    let mut fields = serde_json::Map::new();
    fields.insert("command".into(), json!(result.command.iter().map(lossy).collect::<Vec<_>>()));
    fields.insert("response".into(), json!(result.response));
    fields.insert("cwd".into(), json!(result.cwd.to_string_lossy()));
    fields.insert(
        "exit".into(),
        match result.exit {
            Exit::Code(code) => json!(code),
            Exit::Timeout => json!("timeout"),
        },
    );
    fields.insert("stdout".into(), json!(String::from_utf8_lossy(&result.stdout)));
    fields.insert("stderr".into(), json!(String::from_utf8_lossy(&result.stderr)));
    if let Some(reference) = &result.reference {
        fields.insert("reference".into(), Value::Object(invocation(reference)));
    }
    fields
}

fn finding(finding: &Finding) -> Value {
    let mut fields = serde_json::Map::new();
    fields.insert("driver".into(), json!(finding.driver));
    fields.insert("contract".into(), json!(finding.contract));
    fields.insert("case".into(), json!(finding.case));
    fields.insert("detail".into(), json!(finding.detail));
    let kind = if finding.contract == "shared-control-symmetry" { "design-review" } else { "behavior" };
    fields.insert("kind".into(), json!(kind));
    fields.extend(invocation(&finding.result));
    Value::Object(fields)
}

/// Everything a run found.
pub struct Report<'a> {
    pub provenance: Value,
    pub invocations: usize,
    pub checks: &'a BTreeMap<&'static str, usize>,
    pub seconds: f64,
    pub findings: &'a [Finding],
}

/// Write the report, and return the summary's first line.
pub fn save(work: &Path, report: &Report<'_>) -> std::io::Result<String> {
    let value = json!({
        "provenance": report.provenance,
        "invocations": report.invocations,
        "checks": report.checks,
        "seconds": report.seconds,
        "findings": report.findings.iter().map(finding).collect::<Vec<_>>(),
    });
    let path = work.join("findings.json");
    let temporary = path.with_extension("tmp");
    std::fs::write(&temporary, serde_json::to_string_pretty(&value).map_err(std::io::Error::other)? + "\n")?;
    std::fs::rename(&temporary, &path)?;
    let mut groups: BTreeMap<(&str, &str), (usize, &Finding)> = BTreeMap::new();
    for finding in report.findings {
        groups.entry((finding.driver, finding.contract)).or_insert((0, finding)).0 += 1;
    }
    let first = format!(
        "{} invocations; {} checks; {} failures in {} driver/contract groups.",
        report.invocations,
        report.checks.values().sum::<usize>(),
        report.findings.len(),
        groups.len()
    );
    let mut lines = vec![first.clone()];
    for ((driver, contract), (count, example)) in &groups {
        let command: Vec<String> = example.result.command.iter().map(|arg| shlex_quote(&lossy(arg))).collect();
        lines.push(format!("\n{driver}: {contract} ({count})"));
        lines.push(format!("  {}", example.case));
        lines.push(format!("  cd {} && {}", shlex_quote(&example.result.cwd.to_string_lossy()), command.join(" ")));
    }
    std::fs::write(work.join("summary.txt"), lines.join("\n") + "\n")?;
    Ok(first)
}
