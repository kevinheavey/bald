//! Cargo resolves -p names before features. A dependency of a test
//! helper may be shared with the application but only indirect in the
//! consumer. In this case ask Cargo to select the existing helper too.
//! Accept exactly one new test unit, identical to the existing library
//! unit and unreachable from every old root.
use super::*;

pub(super) enum Selection {
    Workspace,
    Direct(String),
    Helper { consumer: String, package: String, features: String, index: usize },
}

fn has_edge(unit: &Value, ix: usize, name: &str) -> bool {
    matches_library(unit)
        && unit["dependencies"]
            .as_array()
            .is_some_and(|edges| edges.iter().any(|e| e["index"] == ix && e["extern_crate_name"] == ident(name)))
}

impl Selection {
    pub(super) fn targeted(
        graph: &Value,
        workspace: &Value,
        changed: &BTreeMap<usize, String>,
        consumer: &Package,
        selected: &Graph,
        roots: &BTreeMap<&str, &Value>,
    ) -> Result<Self> {
        let units = array(&graph["units"])?;
        let mut requested = BTreeSet::new();
        for (&ix, name) in changed {
            let p = &selected[name];
            let package = p.cargo_env.get("CARGO_PKG_NAME").context("missing shared package name")?;
            let mut candidates = array(&workspace["units"])?
                .iter()
                .filter(|u| matches_library(u) && u["pkg_id"] == p.package_id && u["target"] == units[ix]["target"]);
            let wider = candidates.next().context("missing workspace input")?;
            let active = array(&wider["features"])?;
            ensure!(
                candidates.next().is_none()
                    && ident(package) == ident(name)
                    && p.features.iter().all(|f| active.iter().any(|v| v == f)),
                "shared test dependency {name} has different inputs after workspace feature unification"
            );
            for feature in &p.features {
                if !array(&units[ix]["features"])?.iter().any(|f| f == feature) {
                    ensure!(
                        !feature.contains([',', '/']) && !feature.contains(char::is_whitespace),
                        "invalid feature name"
                    );
                    requested.insert(format!("{package}/{feature}"));
                }
            }
        }
        ensure!(!requested.is_empty(), "missing direct features");
        let features = requested.into_iter().collect::<Vec<_>>().join(",");
        if changed.iter().all(|(&ix, name)| {
            consumer.deps.contains(name)
                && units.iter().any(|u| u["pkg_id"] == consumer.package_id && has_edge(u, ix, name))
        }) {
            return Ok(Self::Direct(features));
        }
        let mut helpers = units.iter().enumerate().filter(|(_, u)| {
            roots.values().any(|r| r == u)
                && u["pkg_id"].as_str().is_some_and(|p| p.starts_with("path+"))
                && changed.iter().all(|(&ix, name)| has_edge(u, ix, name))
        });
        let (index, helper) = helpers.next().context("no direct test helper owns the required feature edges")?;
        let package = text(&helper["pkg_id"])?.to_owned();
        ensure!(
            helpers.next().is_none()
                && consumer.package_id.starts_with("path+")
                && package != consumer.package_id
                && units.iter().filter(|u| u["pkg_id"] == package).count() == 1
                && !array(&graph["roots"])?.contains(&json!(index)),
            "ambiguous shared test helper"
        );
        Ok(Self::Helper { consumer: consumer.package_id.clone(), package, features, index })
    }

    pub(super) fn flags(&self) -> Vec<&str> {
        match self {
            Self::Workspace => FLAGS.to_vec(),
            Self::Direct(features) => vec!["--features", features],
            Self::Helper { consumer, package, features, .. } => {
                vec!["-p", consumer, "-p", package, "--features", features]
            }
        }
    }

    pub(super) fn verify(&self, expected: &Value, got: &Value) -> Result<()> {
        if let Self::Helper { index, .. } = self {
            ensure!(
                scripts::equivalent(&additional_test(expected, *index)?, got)?,
                "shared test helper changed another unit, edge, root or feature"
            );
        } else {
            ensure!(
                scripts::equivalent(expected, got)?,
                "shared test dependency has different inputs after direct feature selection"
            );
        }
        Ok(())
    }

    pub(super) fn record(&self, result: &mut Value, checked: &Value, output: &[u8]) -> Result<()> {
        let mode = match self {
            Self::Workspace => "workspace",
            Self::Direct(features) => {
                result["direct_features"] = json!(features);
                "direct"
            }
            Self::Helper { consumer, package, features, index } => {
                // Cargo's unit graph describes both checks identically.
                // The actual compiler events distinguish library and test.
                let helper = &checked["units"][*index];
                let mut modes = Vec::new();
                for row in std::str::from_utf8(output)?.lines() {
                    let event: Value = serde_json::from_str(row)?;
                    if event["reason"] == "compiler-artifact" && event["package_id"] == *package {
                        ensure!(
                            event["target"] == helper["target"] && event["features"] == helper["features"],
                            "unexpected supplemental helper target"
                        );
                        modes.push(event["profile"]["test"].as_bool().context("missing helper mode")?);
                    }
                }
                modes.sort_unstable();
                ensure!(modes == [false, true], "expected separate library and test checks for the helper");
                result["helper"] = json!({"package_id":package,"consumer":consumer,"features":features,
                    "unit":helper, "checked":["library","test"]});
                result["scope"] = json!(
                    "Supplemental Rust tests only. Selecting the helper adds its library as a root and one matching test root. Every original unit, root and edge agrees after adjusting indices and the checked features."
                );
                "helper"
            }
        };
        result["checked"] = json!(["isolated", mode]);
        Ok(())
    }
}

fn additional_test(graph: &Value, index: usize) -> Result<Value> {
    let mut expanded = graph.clone();
    let mut roots =
        array(&graph["roots"])?.iter().map(|v| v.as_u64().context("invalid test root")).collect::<Result<Vec<_>>>()?;
    let units = expanded["units"].as_array_mut().context("missing test graph")?;
    let original_size = u64::try_from(units.len())?;
    let next = u64::try_from(index.checked_add(1).context("invalid helper index")?)?;
    ensure!(next <= original_size, "missing helper");
    let adjust = |v: u64| -> Result<u64> {
        ensure!(v < original_size, "invalid unit index");
        Ok(v + u64::from(v >= next))
    };
    for unit in units.iter_mut() {
        for edge in unit["dependencies"].as_array_mut().context("missing test dependencies")? {
            edge["index"] = json!(adjust(edge["index"].as_u64().context("missing test edge")?)?);
        }
    }
    units.insert(index + 1, units[index].clone());
    for r in &mut roots {
        *r = adjust(*r)?;
    }
    roots.extend([next - 1, next]);
    roots.sort_unstable();
    ensure!(roots.windows(2).all(|w| w[0] < w[1]), "duplicated test graph root");
    expanded["roots"] = json!(roots);
    Ok(expanded)
}
