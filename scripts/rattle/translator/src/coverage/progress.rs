//! Count each selected Cargo package once. The probe denominators alone
//! omit everything that had to stop during generation.
use crate::bindings::{PARTIAL, STAGE};
use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

#[derive(Default, Debug, serde::Serialize)]
pub(super) struct Progress {
    generated_libraries: usize,
    #[serde(skip_serializing_if = "is_zero")]
    generated_binaries: usize,
    generated_bindings: usize,
    passed_mir: usize,
    workspace_passed: usize,
    external_passed: usize,
    unchanged: usize,
    automatic_rewrites: usize,
    manual: usize,
    direct_failures: usize,
    dependency_blocked: usize,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

impl Progress {
    pub(super) fn count(plan: &Value, coverage: &Value) -> Result<Self> {
        let entries = coverage["packages"].as_object().context("missing coverage inventory")?;
        let packages = plan["packages"].as_object().context("missing generation inventory")?;
        ensure!(packages.len() == entries.len() && coverage["selected"] == entries.len(), "inconsistent selection");
        let mut counts = Self::default();
        let mut native = 0;
        let mut partial = 0;
        for (name, status) in entries {
            let package = packages.get(name).context("coverage outside generation plan")?;
            let kind = package["classification"].as_str().context("missing package classification")?;
            let stage = status["stage"].as_str().context("missing package outcome")?;
            let generated = !matches!(stage, "generation" | "blocked before generation");
            ensure!(
                package["eligible"] == generated && generated == (kind != "unsupported"),
                "inconsistent generation outcome for {name}"
            );
            let binding = matches!(kind, STAGE | PARTIAL);
            if generated {
                if package["binaries"].as_array().is_some_and(|b| !b.is_empty()) {
                    ensure!(!binding, "unexpected binary binding {name}");
                    counts.generated_binaries += 1;
                } else if binding {
                    counts.generated_bindings += 1;
                } else {
                    counts.generated_libraries += 1;
                }
            }
            match stage {
                "passed MIR" => {
                    match kind {
                        "identity" => counts.unchanged += 1,
                        "compatibility" | "experimental" => counts.automatic_rewrites += 1,
                        "manual" => counts.manual += 1,
                        _ => bail!("unexpected translated library classification {kind} for {name}"),
                    }
                    if package["external"].as_bool().context("missing package origin")? {
                        counts.external_passed += 1;
                    } else {
                        counts.workspace_passed += 1;
                    }
                    counts.passed_mir += 1;
                }
                STAGE | PARTIAL => {
                    ensure!(kind == stage, "inconsistent foreign interface classification for {name}");
                    if stage == STAGE {
                        native += 1;
                    } else {
                        partial += 1;
                    }
                }
                "generation" | "interface" | "mir" => counts.direct_failures += 1,
                "blocked" | "blocked before generation" => counts.dependency_blocked += 1,
                _ => bail!("unknown coverage stage {stage}"),
            }
        }
        let generated = counts.generated_libraries + counts.generated_bindings + counts.generated_binaries;
        ensure!(
            coverage["generated"] == generated
                && plan["eligible_count"] == generated
                && coverage["partial_bindings"] == partial
                && coverage["native_declarations"] == native
                && entries.len()
                    == counts.passed_mir + counts.direct_failures + counts.dependency_blocked + partial + native,
            "inconsistent coverage totals"
        );
        Ok(counts)
    }
    pub(super) fn print(&self, selected: usize) {
        println!(
            "{} of {selected} selected Cargo packages passed MIR ({} workspace, {} external).",
            self.passed_mir, self.workspace_passed, self.external_passed
        );
        println!(
            "Of the passing packages, {} used unchanged source, {} used automatic rewrites and {} used manual translations.",
            self.unchanged, self.automatic_rewrites, self.manual
        );
        println!(
            "Generated outputs (libraries {}, binaries {}, bindings {}). Direct failures {}. Blocked by dependencies {}.",
            self.generated_libraries,
            self.generated_binaries,
            self.generated_bindings,
            self.direct_failures,
            self.dependency_blocked
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn whole_selection_across_generation_and_probe() -> Result<()> {
        let mut plan = json!({"packages":{},"eligible_count":8});
        let mut report =
            json!({"selected":10,"generated":8,"native_declarations":1,"partial_bindings":1,"packages":{}});
        for (index, (kind, stage, external)) in [
            ("identity", "passed MIR", false),
            ("experimental", "passed MIR", true),
            ("compatibility", "passed MIR", false),
            ("manual", "passed MIR", false),
            (PARTIAL, PARTIAL, true),
            (STAGE, STAGE, true),
            ("experimental", "interface", true),
            ("identity", "blocked", false),
            ("unsupported", "generation", true),
            ("unsupported", "blocked before generation", false),
        ]
        .into_iter()
        .enumerate()
        {
            let name = format!("unit{index}");
            plan["packages"][&name] = json!({"classification":kind,"eligible":index<8,"external":external});
            report["packages"][&name] = json!({"stage":stage});
        }
        let result = Progress::count(&plan, &report)?;
        assert_eq!(
            json!(result),
            json!({
                "generated_libraries":6,"generated_bindings":2,
                "passed_mir":4,"workspace_passed":3,"external_passed":1,
                "unchanged":1,"automatic_rewrites":2,"manual":1,
                "direct_failures":2,"dependency_blocked":2
            })
        );
        plan["packages"]["unit1"]["binaries"] = json!(["src/main.rs"]);
        let bin = Progress::count(&plan, &report)?;
        assert_eq!(bin.generated_libraries, 5);
        assert_eq!(json!(bin)["generated_binaries"], 1);
        assert_eq!(bin.passed_mir, 4);
        plan["packages"]["unit1"]["binaries"] = json!([]);
        // An interface that failed its compiler check was still generated
        // as bindings, and must not increase the count of translated libraries.
        plan["packages"]["unit6"]["classification"] = json!(PARTIAL);
        let result = Progress::count(&plan, &report)?;
        assert_eq!(result.generated_libraries, 5);
        assert_eq!(result.generated_bindings, 3);
        assert_eq!(result.passed_mir, 4);
        assert_eq!(result.direct_failures, 2);
        for (name, kind) in [("unit1", STAGE), ("unit2", "future"), ("unit4", "identity"), ("unit9", "experimental")] {
            let mut wrong = plan.clone();
            wrong["packages"][name]["classification"] = json!(kind);
            assert!(Progress::count(&wrong, &report).is_err());
        }
        for key in ["selected", "generated", "native_declarations", "partial_bindings"] {
            let mut wrong = report.clone();
            wrong[key] = json!(0);
            assert!(Progress::count(&plan, &wrong).is_err());
        }
        Ok(())
    }
}
