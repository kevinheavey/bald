//! Account for the complete selected Cargo closure. The MIR probe runs
//! only on the generated subset, which can be much smaller.
mod progress;
use crate::graph::Graph;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

fn causes<'a>(
    name: &'a str,
    graph: &'a Graph,
    selected: &BTreeSet<String>,
    direct: &BTreeSet<&'a str>,
    stack: &mut BTreeSet<&'a str>,
    memo: &mut BTreeMap<&'a str, BTreeSet<&'a str>>,
) -> Result<BTreeSet<&'a str>> {
    if let Some(result) = memo.get(name) {
        return Ok(result.clone());
    }
    ensure!(stack.insert(name), "cyclic Cargo closure at {name}");
    let mut roots = BTreeSet::new();
    if direct.contains(name) {
        roots.insert(name);
    }
    for dep in &graph[name].deps {
        ensure!(selected.contains(dep), "missing dependency {name} -> {dep}");
        roots.extend(causes(dep, graph, selected, direct, stack, memo)?);
    }
    stack.remove(name);
    memo.insert(name, roots.clone());
    Ok(roots)
}

fn analyze(graph: &Graph, selected: &BTreeSet<String>, probes: &BTreeMap<String, Value>) -> Result<Value> {
    ensure!(probes.keys().all(|n| selected.contains(n)), "probe outside selected graph");
    let mut direct = BTreeSet::new();
    let mut totals = BTreeMap::<&str, BTreeMap<&str, usize>>::new();
    let mut stages = BTreeMap::new();
    for name in selected {
        let pkg = graph.get(name).context("missing selected package")?;
        let stage = match probes.get(name) {
            Some(p) => {
                ensure!(pkg.blockers.is_empty(), "probe for unsupported package {name}");
                let stage = p["stage"].as_str().context("missing probe result")?;
                ensure!(
                    matches!(
                        stage,
                        "passed MIR"
                            | "interface"
                            | "mir"
                            | "blocked"
                            | crate::bindings::STAGE
                            | crate::bindings::PARTIAL
                    ),
                    "unexpected stage {stage}"
                );
                if matches!(stage, crate::bindings::STAGE | crate::bindings::PARTIAL) {
                    ensure!(
                        pkg.external
                            && p["mir"] == true
                            && pkg.deps.is_empty()
                            && p["label"].as_str().is_some_and(|s| s.starts_with("//bald_translated/")
                                && s.ends_with(&format!("/{}", crate::graph::ident(name)))),
                        "invalid binding status for {name}"
                    );
                }
                stage
            }
            None if !pkg.blockers.is_empty() => "generation",
            None => "blocked before generation",
        };
        if matches!(stage, "generation" | "interface" | "mir") {
            direct.insert(name.as_str());
        }
        let group = if pkg.external { "external" } else { "workspace" };
        *totals.entry(group).or_default().entry(stage).or_default() += 1;
        stages.insert(name.as_str(), stage);
    }
    let mut entries = BTreeMap::new();
    let mut impact = BTreeMap::<&str, (usize, usize)>::new();
    let mut memo = BTreeMap::new();
    for name in selected {
        let stage = stages[name.as_str()];
        let upstream = causes(name, graph, selected, &direct, &mut BTreeSet::new(), &mut memo)?;
        ensure!(
            upstream.is_empty() == matches!(stage, "passed MIR" | crate::bindings::STAGE | crate::bindings::PARTIAL),
            "inconsistent blockers for {name}"
        );
        for &cause in &upstream {
            let count = impact.entry(cause).or_default();
            count.0 += 1;
            count.1 += usize::from(upstream.len() == 1);
        }
        entries.insert(name, json!({"stage":stage,"known_blockers":upstream}));
    }
    let mut ranked: Vec<_> = impact.into_iter().collect();
    ranked.sort_by_key(|(name, counts)| (std::cmp::Reverse(*counts), *name));
    let blockers = ranked.into_iter().map(|(name,(affected,only))| {
        json!({"package":name,"stage":stages[name],"affected_including_self":affected,"sole_known_blocker":only})
    }).collect::<Vec<_>>();
    Ok(json!({
        "scope":"Selected Cargo packages. Native declarations and partial bindings count separately from translated libraries. Counts overlap. Removing one blocker can expose further failures. MIR is not a proof or runtime result.",
        "partial_bindings":stages.values().filter(|s|**s==crate::bindings::PARTIAL).count(),
        "native_declarations":stages.values().filter(|s|**s==crate::bindings::STAGE).count(),
        "selected":selected.len(),"generated":probes.len(),"totals":totals,"blockers":blockers,"packages":entries
    }))
}

pub fn write(graph: &Graph, selected: &BTreeSet<String>, output: &Path, plan: &Value) -> Result<()> {
    let probes = serde_json::from_slice(&fs::read(output.join("probes.json"))?)?;
    let mut report = analyze(graph, selected, &probes)?;
    let progress = progress::Progress::count(plan, &report)?;
    report["progress"] = json!(progress);
    println!("Complete selected closure {}", report["totals"]);
    progress.print(selected.len());
    crate::save_json(&output.join("coverage.json"), &report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Package;

    #[test]
    fn native_interfaces_do_not_count_as_translated_libraries() -> Result<()> {
        let mut g = Graph::from([
            ("abi".into(), Package { external: true, ..Default::default() }),
            ("a".into(), Package { deps: BTreeSet::from(["abi".into()]), ..Default::default() }),
            (
                "b".into(),
                Package {
                    deps: BTreeSet::from(["abi".into()]),
                    blockers: BTreeSet::from(["not C".into()]),
                    ..Default::default()
                },
            ),
        ]);
        let selected = g.keys().cloned().collect();
        let mut probes = BTreeMap::from([
            (
                "abi".into(),
                json!({"stage":crate::bindings::STAGE,"mir":true,"label":format!("//bald_translated/{}/abi","1".repeat(64))}),
            ),
            ("a".into(), json!({"stage":"passed MIR"})),
        ]);
        let report = analyze(&g, &selected, &probes)?;
        assert_eq!(report["native_declarations"], 1);
        assert_eq!(
            report["totals"],
            json!({"workspace":{"passed MIR":1,"generation":1},"external":{"native declarations":1}})
        );
        assert_eq!(report["packages"]["b"]["known_blockers"], json!(["b"]));
        assert_eq!(report["partial_bindings"], 0);
        let mut partial = probes.clone();
        partial.get_mut("abi").unwrap()["stage"] = json!(crate::bindings::PARTIAL);
        let mixed = analyze(&g, &selected, &partial)?;
        assert_eq!(mixed["native_declarations"], 0);
        assert_eq!(mixed["partial_bindings"], 1);
        assert_eq!(mixed["totals"]["external"], json!({"partial bindings":1}));
        partial.get_mut("abi").unwrap()["mir"] = json!(false);
        assert!(analyze(&g, &selected, &partial).is_err());
        g.get_mut("abi").unwrap().external = false;
        assert!(analyze(&g, &selected, &probes).is_err());
        g.get_mut("abi").unwrap().external = true;
        probes.get_mut("abi").unwrap()["mir"] = json!(false);
        assert!(analyze(&g, &selected, &probes).is_err());
        Ok(())
    }

    #[test]
    fn separate_direct_and_propagated_failures_across_a_diamond() -> Result<()> {
        let mut g = Graph::new();
        for (name, deps) in [
            ("a", &[][..]),
            ("b", &["a"]),
            ("c", &["a"]),
            ("d", &["b", "c"]),
            ("e", &[]),
            ("f", &["e"]),
            ("g", &["d", "f"]),
            ("h", &[]),
        ] {
            g.insert(name.into(), Package { deps: deps.iter().map(|s| s.to_string()).collect(), ..Default::default() });
        }
        g.get_mut("a").unwrap().blockers.insert("unsupported".into());
        let mut results = BTreeMap::from([
            ("e".into(), json!({"stage":"interface"})),
            ("f".into(), json!({"stage":"blocked"})),
            ("h".into(), json!({"stage":"passed MIR"})),
        ]);
        let selected = g.keys().cloned().collect();
        let report = analyze(&g, &selected, &results)?;
        assert_eq!(report["packages"]["g"]["known_blockers"], json!(["a", "e"]));
        assert_eq!(report["blockers"][0]["affected_including_self"], 5);
        assert_eq!(report["blockers"][0]["sole_known_blocker"], 4);
        assert_eq!(report["selected"], 8);
        assert_eq!(report["generated"], 3);
        results.insert("g".into(), json!({"stage":"passed MIR"}));
        assert!(analyze(&g, &selected, &results).is_err());
        results.remove("g");
        results.remove("h");
        assert!(analyze(&g, &selected, &results).is_err());
        Ok(())
    }
}
