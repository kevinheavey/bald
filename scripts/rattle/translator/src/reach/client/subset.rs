//! A linker survey may have a complete Cargo comparison and independent
//! Rattle failures. Never promote it to a successful reach result.
use super::*;

#[cfg(test)]
mod tests;

// Re-emitting a package also reproduces its Bazel test target. If that
// target used a library outside the release closure, validate it against
// the same survey. Never add it to the client's --extern arguments.
pub(super) fn test_labels(
    graph: &Graph,
    plan: &Value,
    probes: &Value,
    captured: &Value,
    selected: &BTreeSet<String>,
) -> Result<BTreeMap<String, String>> {
    let mut extra = BTreeMap::new();
    for name in selected {
        let changes = &plan["packages"][name]["transformations"];
        for change in changes.as_array().into_iter().flatten() {
            let tests = &change["test_graph"];
            let Some(imports) = tests.get("rattle_test_dependencies") else { continue };
            let imports = imports.as_object().context("invalid supplemental test dependencies")?;
            let records = tests["supplemental_test_dependencies"].as_object().context("missing test graph")?;
            ensure!(!imports.is_empty() && imports.keys().eq(records.keys()), "incomplete supplemental test graph");
            for (alias, label) in imports {
                let mut units =
                    graph.iter().filter(|(n, p)| ident(n) == *alias && p.package_id == records[alias]["package_id"]);
                let (key, p) = units.next().context("missing test package")?;
                let item = &plan["packages"][key];
                ensure!(
                    units.next().is_none()
                        && key != name
                        && graph[name].dev_names.contains(alias)
                        && !graph[name].deps.contains(key)
                        && label == &captured[key]
                        && item["label"] == *label
                        && item["eligible"] == true
                        && item["features"] == json!(p.features)
                        && records[alias]["features"] == item["features"]
                        && item["package_id"] == p.package_id
                        && item["cargo_profile"] == p.profile
                        && item["dependencies"] == json!(p.deps)
                        && p.aliases_match(item)
                        && p.deps.is_subset(selected)
                        && probes[key] == json!({"stage":"passed MIR"}),
                    "changed or unchecked test dependency {key} for {name}"
                );
                if !selected.contains(key) {
                    extra.insert(key.clone(), label.as_str().context("invalid test label")?.to_owned());
                }
            }
        }
    }
    Ok(extra)
}

pub(super) fn validate(manifest: &Value, report: &Value, probes: &Value, summary: &Value, plan: &Value) -> Result<()> {
    let app = report["application"].as_str().context("missing application")?;
    let packages = plan["packages"].as_object().context("missing application packages")?;
    let labels = report["labels"].as_object().context("missing application labels")?;
    let results = probes.as_object().context("missing application probes")?;
    ensure!(
        manifest["status"] == "failed"
            && manifest["args"] == json!(["reach", app, "--release"])
            && report["scope"] == "selected application only"
            && report["flags"] == json!(["--release", "--bin", app])
            && plan["scope"] == json!({"application":app,"report":"report.json","reusable_libraries":false})
            && plan["target"] == graph::TARGET
            && plan["action"] == "reach"
            && plan["roots"] == json!([app])
            && plan["cargo_flags"] == report["flags"]
            && report["comparison"]["units"] == packages.len()
            && report["expected_units"].as_object().is_some_and(|u| u.len() == packages.len())
            && packages.contains_key(app)
            && !labels.is_empty()
            && labels.keys().eq(results.keys()),
        "expected a complete application survey"
    );
    let mut counts = BTreeMap::<_, BTreeMap<_, usize>>::new();
    for (stage, field) in
        [(crate::bindings::STAGE, "native_declarations"), (crate::bindings::PARTIAL, "partial_bindings")]
    {
        let mut members = 0usize;
        for (name, p) in packages.iter().filter(|(_, p)| p["classification"] == stage) {
            ensure!(p["external"] == true && results.contains_key(name), "inconsistent binding provider {name}");
            members += 1;
        }
        ensure!(plan.get(field).map_or(members == 0, |count| count == members), "inconsistent count for {stage}");
    }
    let mut failures = 0;
    for (name, package) in packages {
        let unit = &report["expected_units"][ident(name)];
        ensure!(
            unit["package_id"].is_string()
                && unit["package_id"] == package["package_id"]
                && package["label"] == report["labels"][name]
                && package["eligible"] == labels.contains_key(name),
            "inconsistent survey inventory for {name}"
        );
        let Some(probe) = results.get(name) else {
            failures += 1;
            continue;
        };
        let stage = probe["stage"].as_str().context("missing probe stage")?;
        match stage {
            "passed MIR" => ensure!(
                !matches!(package["classification"].as_str(), Some(crate::bindings::PARTIAL | crate::bindings::STAGE)),
                "misclassified binding provider {name}"
            ),
            crate::bindings::STAGE | crate::bindings::PARTIAL => ensure!(
                package["classification"] == stage
                    && probe["mir"] == true
                    && probe["label"].is_string()
                    && package["label"] == probe["label"],
                "inconsistent binding provider {name}"
            ),
            "blocked" | "interface" | "mir" => failures += 1,
            _ => bail!("unknown survey outcome for {name}"),
        }
        let group =
            if package["external"].as_bool().context("missing package origin")? { "external" } else { "workspace" };
        *counts.entry(group).or_default().entry(stage).or_default() += 1;
    }
    ensure!(failures > 0 && json!(counts) == *summary, "inconsistent survey outcomes");
    Ok(())
}

// Propose roots from ordinary Rust paths in the client. Cargo determines
// the closure. The actual driver must still compile with only that closure.
#[derive(Default)]
struct Paths(BTreeSet<String>);
impl Paths {
    fn record(&mut self, name: &syn::Ident) {
        use syn::ext::IdentExt;
        self.0.insert(name.unraw().to_string());
    }

    fn imports(&mut self, tree: &syn::UseTree) {
        match tree {
            syn::UseTree::Group(group) => group.items.iter().for_each(|part| self.imports(part)),
            syn::UseTree::Glob(_) => (),
            syn::UseTree::Path(p) => self.record(&p.ident),
            syn::UseTree::Name(n) => self.record(&n.ident),
            syn::UseTree::Rename(n) => self.record(&n.ident),
        }
    }
}
impl<'a> Visit<'a> for Paths {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        self.imports(&item.tree);
    }
    fn visit_item_extern_crate(&mut self, item: &'a syn::ItemExternCrate) {
        self.record(&item.ident);
    }
    fn visit_path(&mut self, path: &'a syn::Path) {
        if path.segments.len() > 1
            && let Some(head) = path.segments.first()
        {
            self.record(&head.ident);
        }
        for segment in &path.segments {
            self.visit_path_arguments(&segment.arguments);
        }
    }
}

pub(super) fn select(
    graph: &Graph,
    plan: &Value,
    probes: &Value,
    labels: &mut BTreeMap<String, String>,
    driver: &[u8],
) -> Result<Value> {
    let mut paths = Paths::default();
    paths.visit_file(&syn::parse_file(std::str::from_utf8(driver)?)?);
    let roots = graph.keys().filter(|k| paths.0.contains(&ident(k))).cloned().collect::<Vec<_>>();
    ensure!(!roots.is_empty(), "no application library path in the client");
    let closure = graph::closure(graph, &roots)?;
    let mut targets = BTreeSet::new();
    for name in &closure {
        let entry = &plan["packages"][name];
        let pkg = &graph[name];
        ensure!(
            targets.insert(ident(name))
                && labels.contains_key(name)
                && entry["label"] == labels[name]
                && entry["eligible"] == true
                && entry["blocked_by"] == json!([])
                && entry["blockers"] == json!([])
                && entry["dependencies"] == json!(pkg.deps)
                && pkg.aliases_match(entry)
                && entry["package_id"] == pkg.package_id
                && entry["features"] == json!(pkg.features)
                && entry["cargo_profile"] == pkg.profile
                && probes[name] == json!({"stage":"passed MIR"}),
            "incomplete, changed or unchecked client dependency {name}"
        );
    }
    labels.retain(|k, _| closure.contains(k));
    Ok(json!({"application_status":"failed", "scope":"client only", "roots":roots,
        "packages":closure, "driver_sha256":reports::digest_bytes(driver)}))
}
