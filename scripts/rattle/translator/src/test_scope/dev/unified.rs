//! A resolver-v3 workspace can enable extra features of a library
//! shared by a test helper and the selected application. Ask Cargo to
//! reproduce the application selection and compare the entire graph.
use super::*;

mod selection;
use selection::Selection;

#[cfg(test)]
mod tests;

const FLAGS: [&str; 3] = ["-Zfeature-unification", "--config", "resolver.feature-unification=\"workspace\""];

pub(super) struct Alignment {
    graph: Value,
    changes: BTreeMap<usize, String>,
    baseline: Value,
    request: Selection,
}

fn matches_library(unit: &Value) -> bool {
    unit["mode"] == "check" && unit["platform"] == TARGET && unit["target"]["kind"] == json!(["lib"])
}

// Only change the feature vectors on a selected library and its own
// run-custom-build -> build pair. The compiler, all host dependencies,
// profiles, edges and unit identities must still compare byte for byte.
fn set_features(graph: &mut Value, ix: usize, p: &Package) -> Result<()> {
    let units = graph["units"].as_array_mut().context("missing test units")?;
    let original = units[ix]["features"].clone();
    let features = json!(p.features);
    units[ix]["features"] = features.clone();
    let mut parent = ix;
    for (mode, target) in [("run-custom-build", json!(TARGET)), ("build", Value::Null)] {
        let mut found = None;
        for edge in array(&units[parent]["dependencies"])? {
            let child = usize::try_from(edge["index"].as_u64().context("missing build edge")?)?;
            let unit = units.get(child).context("invalid build edge")?;
            if unit["pkg_id"] != p.package_id {
                continue;
            }
            ensure!(
                unit["mode"] == mode
                    && unit["platform"] == target
                    && unit["target"]["kind"] == json!(["custom-build"])
                    && unit["features"] == original
                    && found.replace(child).is_none(),
                "unexpected feature input on shared build script"
            );
        }
        if parent == ix && p.script.is_none() && found.is_none() {
            return Ok(());
        }
        let script = found.context("missing shared build script edge")?;
        ensure!(p.script.is_some(), "unverified shared build script");
        units[script]["features"] = features.clone();
        parent = script;
    }
    Ok(())
}

pub(super) fn propose(
    graph: &Value,
    roots: &BTreeMap<&str, &Value>,
    regular: &BTreeSet<String>,
    selected: &Graph,
    consumer: &Package,
    resolve: impl Fn(&[&str]) -> Result<Value>,
) -> Result<Option<Alignment>> {
    let units = array(&graph["units"])?;
    let normal = |u: &Value| regular.iter().find(|name| selected[*name].package_id == u["pkg_id"]);
    let mut pending = roots.values().copied().filter(|u| normal(u).is_none()).collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    let mut changed = BTreeMap::new();
    while let Some(u) = pending.pop() {
        if !matches_library(u) || !text(&u["pkg_id"])?.starts_with("path+") {
            continue;
        }
        for e in array(&u["dependencies"])? {
            let ix = usize::try_from(e["index"].as_u64().context("missing helper input")?)?;
            if !seen.insert(ix) {
                continue;
            }
            let dep = units.get(ix).context("unknown helper input")?;
            let Some(name) = normal(dep) else {
                pending.push(dep);
                continue;
            };
            let p = &selected[name];
            if dep["features"] == json!(p.features) {
                continue;
            }
            ensure!(
                matches_library(dep)
                    && dep["target"]["name"] == ident(name)
                    && dep["target"]["src_path"] == json!(origin(p).join("lib.rs"))
                    && array(&dep["features"])?.iter().all(|f| p.features.iter().any(|v| v == f)),
                "shared test dependency {name} has different inputs"
            );
            changed.insert(ix, name.clone());
        }
    }
    if changed.is_empty() {
        return Ok(None);
    }
    let workspace = resolve(&FLAGS)?;
    let mut expected = graph.clone();
    for (&ix, name) in &changed {
        set_features(&mut expected, ix, &selected[name])?;
    }
    let request = if workspace == expected {
        Selection::Workspace
    } else {
        let targeted = Selection::targeted(graph, &workspace, &changed, consumer, selected, roots)?;
        let precise = resolve(&targeted.flags())?;
        targeted.verify(&expected, &precise)?;
        targeted
    };
    Ok(Some(Alignment { graph: expected, changes: changed, baseline: graph.clone(), request }))
}

impl Alignment {
    pub(super) fn graph(&self) -> &Value {
        &self.graph
    }
    pub(super) fn flags(&self) -> Vec<&str> {
        self.request.flags()
    }
    pub(super) fn evidence(&self, first: &[u8], second: &[u8], selected: &Graph) -> Result<Value> {
        let mut entries = BTreeMap::new();
        for (&ix, name) in &self.changes {
            let old = &self.baseline["units"][ix];
            let next = &self.graph["units"][ix];
            let mut item =
                json!({"package_id":next["pkg_id"],"isolated_features":old["features"],"features":next["features"]});
            if let Some(script) = &selected[name].script {
                let mut found = None;
                for row in std::str::from_utf8(second)?.lines() {
                    let event: Value = serde_json::from_str(row)?;
                    if event["reason"] == "build-script-executed" && event["package_id"] == next["pkg_id"] {
                        ensure!(found.is_none(), "multiple shared build scripts for {name}");
                        found = Some(crate::script::test_script_inputs(&event, script)?);
                    }
                }
                item["build_script"] = found.context("missing supplemental build script")?;
            }
            for (key, bytes, unit) in [("isolated_metadata_sha256", first, old), ("metadata_sha256", second, next)] {
                let mut matched = None;
                for row in std::str::from_utf8(bytes)?.lines() {
                    let event: Value = serde_json::from_str(row)?;
                    if event["reason"] != "compiler-artifact"
                        || event["profile"]["test"] != false
                        || event["package_id"] != unit["pkg_id"]
                        || event["target"] != unit["target"]
                        || event["features"] != unit["features"]
                    {
                        continue;
                    }
                    for file in array(&event["filenames"])? {
                        let path = Path::new(text(file)?);
                        if path.extension().is_some_and(|e| e == "rmeta")
                            && path.components().any(|s| s.as_os_str() == TARGET)
                        {
                            ensure!(matched.replace(digest(path)?).is_none(), "ambiguous unified artifact {name}");
                        }
                    }
                }
                item[key] = json!(matched.with_context(|| format!("missing shared artifact {name}"))?);
            }
            ensure!(entries.insert(name.clone(), item).is_none(), "multiple workspace copies of {name}");
        }
        let mut result = json!({"shared":entries,
            "scope":"Only the supplemental Rust test build. Cargo reproduced the selected feature sets without changing any other unit graph field."});
        self.request.record(&mut result, &self.graph, second)?;
        Ok(result)
    }
}
