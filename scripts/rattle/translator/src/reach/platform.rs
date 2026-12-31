//! Cross-reference expanded expressions against codegen owners across a single
//! Cargo graph. These observations cannot justify pruning code or selecting a
//! fallback CPU implementation. Dynamic dispatch still needs runtime checks.
use super::{definition, location, records};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufRead, BufReader},
    path::Path,
};

#[derive(Serialize)]
struct Unit {
    backend_features: Vec<String>,
    owners: BTreeMap<String, Owner>,
}

#[derive(Default, Serialize)]
struct Owner {
    emitted_by: BTreeSet<String>,
    observations: BTreeSet<Observation>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Observation {
    kind: String,
    position: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    target: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    target_features: Vec<String>,
}

fn features(text: &str) -> Vec<String> {
    if text.is_empty() { vec![] } else { text.split(',').map(str::to_owned).collect() }
}

fn unit_info(unit: &str, input: impl BufRead) -> Result<Unit> {
    let mut rows = input.lines();
    let header = rows.next().context("missing feature header")??;
    let base = header.strip_prefix(&format!("baseline\t{unit}\t")).context("incorrect feature header")?;
    ensure!(!base.contains('\t'), "unexpected feature columns");
    let mut info = Unit { backend_features: features(base), owners: BTreeMap::new() };
    for line in rows {
        let line = line?;
        let fields: Vec<_> = line.split('\t').collect();
        let [owner, kind, position, callee, attrs] = fields.as_slice() else {
            anyhow::bail!("bad platform row in {unit}");
        };
        definition(owner)?;
        ensure!(owner.split_once(':').unwrap().0 == unit, "foreign owner in {unit}");
        ensure!(*position == "_" || location(position).is_some(), "bad platform position");
        let target = match *kind {
            "asm" | "global-asm" | "definition" => {
                ensure!(*callee == "-", "unexpected callee");
                None
            }
            "detection" | "feature-reference" | "core-arch" | "intrinsic" | "foreign" => {
                definition(callee)?;
                Some((*callee).into())
            }
            _ => anyhow::bail!("unknown platform observation {kind:?}"),
        };
        let target_features = features(attrs);
        if matches!(*kind, "feature-reference" | "definition") {
            ensure!(!target_features.is_empty(), "missing features");
        }
        for f in &target_features {
            ensure!(
                matches!(f.split_once(':'), Some((s, "Enabled" | "Implied" | "Forced")) if !s.is_empty()),
                "invalid target feature {f}"
            );
        }
        let row = Observation { kind: (*kind).into(), position: (*position).into(), target, target_features };
        info.owners.entry((*owner).into()).or_default().observations.insert(row);
    }
    Ok(info)
}

pub(super) fn read(dir: &Path) -> Result<Value> {
    let mut units = BTreeMap::new();
    let paths = records(dir)?;
    for path in &paths {
        let unit = path.file_stem().unwrap().to_str().context("invalid target unit")?;
        let source = dir.join(path.with_extension("platform"));
        let input = File::open(&source).with_context(|| format!("missing inventory for {unit}"))?;
        units.insert(unit.to_owned(), unit_info(unit, BufReader::new(input))?);
    }
    // The compiler may print a different path for the same function when
    // instantiating a generic in a downstream unit. Use DefPathHash here too.
    let mut index = BTreeMap::new();
    for unit in units.values_mut() {
        for (name, owner) in &mut unit.owners {
            ensure!(index.insert(definition(name)?, owner).is_none(), "duplicate platform owner");
        }
    }
    for path in &paths {
        let unit = path.file_stem().unwrap().to_str().unwrap();
        let mut rows = super::streams::reader(&dir.join(path))?.lines();
        let header = rows.next().context("missing unit")??;
        ensure!(header.starts_with(&format!("U\t{unit}\t")), "incorrect unit header");
        for row in rows {
            let row = row?;
            // The wrapper writes the full mono block before any bodies.
            if row.starts_with("D\t") {
                break;
            }
            let name = row.strip_prefix("M\t").and_then(|s| s.split_once('\t')).context("invalid mono record")?.0;
            if let Some(owner) = index.get_mut(definition(name)?) {
                owner.emitted_by.insert(unit.into());
            }
        }
    }
    let mut totals = BTreeMap::<&str, usize>::new();
    for info in units.values() {
        for row in info.owners.values().flat_map(|v| &v.observations) {
            *totals.entry(&row.kind).or_default() += 1;
        }
    }
    println!("Platform observations in {} target units: {totals:?}", units.len());
    Ok(json!({"units": units, "totals": totals, "scope":
        "Selected target bodies including uncalled code. Unique by owner, kind, source location, target and features. Emission covers the enclosing owner, not execution of a reference. Detection includes macros named *_feature_detected."}))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_incomplete_or_unknown_observations() -> Result<()> {
        let t = tempfile::tempdir()?;
        std::fs::write(t.path().join("a.reach"), "U\ta\tid\n")?;
        assert!(read(t.path()).is_err());
        for row in [
            "baseline\tb\tsse\n",
            "baseline\ta\t\nbogus",
            "baseline\ta\t\na:DefPathHash(1):f\tcall\t_\t-\t",
            "baseline\ta\t\na:DefPathHash(1):f\tdefinition\tp:3\t-\tavx2:Other",
            "baseline\ta\t\na:DefPathHash(1):f\tfeature-reference\tp:3\t-\tavx2:Enabled",
        ] {
            assert!(unit_info("a", row.as_bytes()).is_err());
        }
        std::fs::write(
            t.path().join("a.platform"),
            "baseline\ta\tsse2\na:DefPathHash(1):f\tdefinition\tp:1\t-\tavx2:Enabled",
        )?;
        std::fs::write(t.path().join("b.reach"), "U\tb\tid2\nM\ta:DefPathHash(1):renamed::f\tp:1\titem\n")?;
        std::fs::write(t.path().join("b.platform"), "baseline\tb\tsse2\n")?;
        assert_eq!(read(t.path())?["units"]["a"]["owners"]["a:DefPathHash(1):f"]["emitted_by"], json!(["b"]));
        Ok(())
    }
}
