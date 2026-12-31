//! Inventory resolved references to unwinding APIs. These are static
//! observations, including function pointers and uninstantiated callers.
use super::{Cut, removed};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

#[derive(Default)]
pub(super) struct Definitions(Option<BTreeMap<String, bool>>);
impl Definitions {
    pub(super) fn standard(&mut self, dir: &Path, unit: &str, target: &str) -> Result<bool> {
        let path = dir.join(format!("{unit}.unwind"));
        if self.0.is_none() {
            let mut entries = BTreeMap::new();
            for row in fs::read_to_string(&path)
                .with_context(|| format!("missing panic identity evidence for {unit}"))?
                .lines()
            {
                let (is_std, name) = row.split_once('\t').context("invalid panic evidence")?;
                ensure!(entries.insert(name.to_owned(), is_std.parse()?).is_none(), "duplicate panic identity");
            }
            self.0 = Some(entries);
        }
        self.0.as_ref().and_then(|a| a.get(target)).copied().context("unclassified panic reference")
    }
}

#[derive(Default)]
pub(super) struct Uses(BTreeMap<String, Vec<String>>);
impl Uses {
    pub(super) fn record(&mut self, unit: &str, row: &str) {
        self.0.entry(unit.into()).or_default().push(row.into());
    }

    pub(super) fn report(&self, units: &Value, selected: &BTreeSet<String>, cuts: &[Cut]) -> Result<Value> {
        let mut by_unit = BTreeMap::new();
        let mut sensitive = 0;
        let mut pruned = 0;
        for (unit, rows) in &self.0 {
            let strategy = units[unit]["profile"]["panic"].as_str().context("missing Cargo panic strategy")?;
            ensure!(matches!(strategy, "unwind" | "abort"), "unknown panic strategy {strategy}");
            let mut sites = vec![];
            for row in rows {
                let fields = row.split('\t').collect::<Vec<_>>();
                let ["R", _, owner, at, target, _] = fields[..] else { anyhow::bail!("invalid unwind reference") };
                let op = target.rsplit("::").next().context("missing panic function")?;
                if removed(row, cuts) {
                    pruned += 1;
                    continue;
                }
                if strategy == "unwind" {
                    sensitive += 1;
                }
                sites.push(json!({"owner":owner,"at":at,"operation":op}));
            }
            if !sites.is_empty() {
                by_unit.insert(unit, json!({"cargo":strategy,"selected":selected.contains(unit),"references":sites}));
            }
        }
        Ok(json!({"target":"abort","unwinding_references":sensitive,"removed_references":pruned,"units":by_unit,
            "scope":"Resolved standard catch_unwind and resume_unwind references retained in the captured Rust application. Includes function pointers and uninstantiated bodies. Other cleanup and panic behavior can differ even with no such references."}))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compiler_identity_and_abort_profile() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let target = "std:DefPathHash(21):std::panic::catch_unwind";
        let mut names = Definitions::default();
        assert!(names.standard(tmp.path(), "consumer", target).is_err());
        let path = tmp.path().join("consumer.unwind");
        fs::write(&path, format!("false\t{target}\n"))?;
        assert!(!names.standard(tmp.path(), "consumer", target)?);
        assert!(names.standard(tmp.path(), "consumer", "other").is_err());
        fs::write(&path, format!("false\t{target}\ntrue\t{target}\n"))?;
        assert!(Definitions::default().standard(tmp.path(), "consumer", target).is_err());
        let mut uses = Uses::default();
        uses.record("consumer", &format!("R\tfile:0\tf\tfile:1\t{target}\t"));
        let units = json!({"consumer":{"profile":{"panic":"abort"}}});
        let report = uses.report(&units, &BTreeSet::new(), &[])?;
        assert_eq!(report["unwinding_references"], 0);
        assert_eq!(report["units"]["consumer"]["selected"], false);
        assert!(uses.report(&json!({}), &BTreeSet::new(), &[]).is_err());
        Ok(())
    }
}
