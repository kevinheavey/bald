//! A record crossing a dependency boundary needs the same nominal
//! definition on both sides. Recompile the dependency against the exact
//! declaration provider being checked. This also keeps a direct import
//! and the same crate re-exported by a dependency at one crate identity.
//! Never cast a record by layout.
use super::forwarded::{Approved, Inputs};
use super::*;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug)]
pub(super) struct PathSet {
    // Topological order, without the consumer or provider.
    via: Vec<String>,
    records: BTreeMap<String, BTreeSet<String>>,
    modules: BTreeSet<String>,
}

fn path_to_provider(graph: &Graph, order: &[String], root: &str, provider: &str) -> Result<Vec<String>> {
    let selected = crate::graph::closure(graph, &[root.to_owned()])?;
    let mut upstream = BTreeSet::from([provider.to_owned()]);
    let mut via = vec![];
    let mut visited = BTreeSet::new();
    for name in order.iter().filter(|n| selected.contains(*n)) {
        ensure!(graph[name].deps.is_subset(&visited) && visited.insert(name.clone()), "out-of-order binding graph");
        if !graph[name].deps.is_disjoint(&upstream) && name != root {
            upstream.insert(name.clone());
            via.push(name.clone());
        }
    }
    ensure!(visited == selected && graph[root].deps.contains(provider), "incomplete binding graph");
    Ok(via)
}

impl PathSet {
    pub(super) fn key(&self) -> &'static str {
        if self.records.is_empty() { "shared_modules" } else { "shared_records" }
    }

    pub(super) fn recorded(path: Option<&Self>, data: &Value) -> bool {
        ["shared_modules", "shared_records"]
            .iter()
            .all(|key| data.get(*key).is_some() == path.is_some_and(|p| p.key() == *key))
    }

    fn find(
        inputs: &Inputs<'_, '_>,
        order: &[String],
        scope: Option<&Value>,
        approved: &Approved,
        name: &str,
        req: &Inventory,
    ) -> Result<Option<Self>> {
        let graph = inputs.graph;
        let provider = inputs.provider;
        let Some(scope) = scope else { return Ok(None) };
        if graph[name].deps.len() < 2
            || graph[name].test_deps.contains(provider)
            || req.modules.is_some()
            || req.exports.is_some()
        {
            return Ok(None);
        }
        let via = path_to_provider(graph, order, name, provider)?;
        let records = via
            .iter()
            .filter_map(|n| {
                let parent = approved.get(n)?;
                let shared = declarations::common_records(&req.entries, &parent.0.entries);
                (!shared.is_empty()).then(|| (n.clone(), shared))
            })
            .collect::<BTreeMap<_, _>>();
        // A shared module can expose an ordinary function, even if no
        // nominal record crosses the boundary. Substituting only the
        // direct --extern leaves a second copy behind the module path.
        // Require a real, checked facade on a path to this consumer.
        let modules = via
            .iter()
            .filter(|n| approved.get(*n).is_some_and(|(i, _)| i.modules.is_some()))
            .cloned()
            .collect::<BTreeSet<_>>();
        if records.is_empty() && modules.is_empty() {
            return Ok(None);
        }
        ensure!(
            scope["validated"] == true
                && scope["scope"] == "selected application only"
                && scope["target"] == crate::graph::TARGET
                && scope["application"].as_str().is_some_and(|s| !s.is_empty()),
            "unvalidated shared binding graph"
        );
        for n in via.iter().map(String::as_str).chain([name, provider]) {
            let id = &scope["expected_units"][ident(n)]["package_id"];
            ensure!(
                id.as_str().is_some_and(|s| !s.is_empty()) && id == &graph[n].package_id,
                "unvalidated shared binding user {n}"
            );
        }
        Ok(Some(Self { via, records, modules }))
    }

    fn sources(&self, inputs: &Inputs<'_, '_>, approved: &Approved) -> Result<BTreeMap<String, String>> {
        let mut hashes = BTreeMap::new();
        for n in &self.via {
            let p = &inputs.graph[n];
            ensure!(
                p.procedures.is_empty() && p.blockers.is_empty() && !p.test_deps.contains(inputs.provider),
                "unavailable shared binding user {n}"
            );
            let hash = crate::emit::hash(&p.src)?;
            if p.deps.contains(inputs.provider) {
                let (req, evidence) = approved.get(n).with_context(|| format!("unapproved shared dependency {n}"))?;
                ensure!(
                    evidence["original_sha256"] == hash && req.shared.is_none(),
                    "changed or nested shared binding user {n}"
                );
            }
            crate::resources::verify(p)?;
            hashes.insert(n.clone(), hash);
        }
        Ok(hashes)
    }

    // Compute the smallest graph that can actually type-check these
    // values. A sibling with a conveniently named import is never added.
    fn private(
        &self,
        inputs: &Inputs<'_, '_>,
        scope: Option<&Value>,
        approved: &Approved,
        name: &str,
        req: &Inventory,
    ) -> Result<Value> {
        self.sources(inputs, approved)?;
        let mut deps =
            self.via.iter().filter_map(|n| approved.get(n).map(|v| (n.clone(), v.clone()))).collect::<Approved>();
        let mut indirect = inputs.capture(&self.via, &deps, scope);
        deps.insert(name.to_owned(), (req.clone(), Value::Null));
        let checked = indirect.combine(inputs, &deps)?;
        let client = variants::Client::new(&checked.catalog, req);
        self.check(inputs, name, &deps, &checked.catalog, &checked.lib, &client)
    }

    pub(super) fn check(
        &self,
        inputs: &Inputs<'_, '_>,
        name: &str,
        approved: &Approved,
        catalog: &Catalog,
        lib: &Metadata,
        client: &variants::Client,
    ) -> Result<Value> {
        let sources = self.sources(inputs, approved)?;
        let r = inputs.r;
        let provider = inputs.provider;
        let graph = inputs.graph;
        let rust = Resolver::for_binding_replay(graph, r)?;
        let model = Resolver::for_binding_replay(graph, r)?;
        rust.seed_bindings(provider, &lib.rust)?;
        model.seed_bindings(provider, lib.fixed.as_deref().unwrap_or(&lib.rust))?;
        let mut parents = BTreeMap::new();
        for n in &self.via {
            let p = &graph[n];
            let id = ident(n);
            // The normal library is the dependency of both consumer
            // modes. Its unedited bodies must still resolve identically.
            let original = r.qualified_mir(&id, p, &p.src, false)?;
            let current = rust.qualified_mir(&id, p, &p.src, false)?;
            ensure!(!original.is_empty(), "empty shared binding MIR for {n}");
            crate::mir_labels::compare(&original, &current)
                .with_context(|| format!("changed binding dependency {n}"))?;
            let mir = r.mir_digest(&id, p, &p.src, false, &original)?;
            if let Some((_, evidence)) = approved.get(n) {
                ensure!(evidence["mir_sha256"][0] == mir, "changed reference MIR for shared binding user {n}");
            }
            parents.insert(n, mir);
            rust.project_dependency(n, p, &p.src)?;
            if let Some((req, _)) = approved.get(n) {
                let variant = variants::Client::new(catalog, req);
                if variant.needed() {
                    let dir = tempfile::tempdir()?;
                    let src = dir.path().join("src");
                    crate::emit::copy(&p.src, &src)?;
                    crate::resources::stage(&src, p, &id, r)?;
                    let check =
                        crate::resolve::CallCheck { resolver: &rust, name: n, package: p, provider, source: &src };
                    variants::specialize_projected(&check, &model, lib, &variant)
                        .with_context(|| format!("fixed binding calls in {n}"))?;
                    model.project_dependency(n, p, &src)?;
                    continue;
                }
            }
            let fixed = model.qualified_mir(&id, p, &p.src, false)?;
            crate::mir_labels::compare(&original, &fixed).with_context(|| format!("fixed binding changed {n}"))?;
            model.project_dependency(n, p, &p.src)?;
        }
        let mut evidence = trial_projected(r, name, &graph[name], provider, lib, client, (&rust, &model))?;
        ensure!(sources == self.sources(inputs, approved)?, "shared binding sources changed during replay");
        evidence[self.key()] =
            json!({"via":self.via,"declarations":self.records,"sources":sources,"library_mir":parents});
        if self.records.is_empty() {
            evidence[self.key()]["facades"] = json!(self.modules);
        }
        Ok(evidence)
    }
}

pub(super) fn private(
    inputs: &Inputs<'_, '_>,
    order: &[String],
    scope: Option<&Value>,
    approved: &Approved,
    name: &str,
    req: &mut Inventory,
) -> Result<Value> {
    if matches!(req.demand_in_lib, LibraryDemand::Inactive) {
        // Do not let an empty set borrow a symbol from the other clients.
        // If rustc actually resolves the direct edge (including a use in
        // a macro, a re-export or an implicit import), a missing --extern
        // file makes compilation fail. Retain all transitive dependencies.
        ensure!(req.entries.is_empty(), "unexpected uses of an inactive dependency");
        let dir = tempfile::tempdir()?;
        let absent = dir.path().join(format!("lib{}.rmeta", ident(inputs.provider)));
        let lib = Metadata { rust: absent.clone(), fixed: None };
        let catalog = Catalog::new([&req.entries])?;
        let client = variants::Client::new(&catalog, req);
        let proof = trial(inputs.r, name, &inputs.graph[name], inputs.provider, &lib, &client)?;
        ensure!(!absent.try_exists()?, "unexpected metadata while checking an inactive dependency");
        return Ok(proof);
    }
    let ordinary = || -> Result<_> {
        let dir = tempfile::tempdir()?;
        let catalog = Catalog::new([&req.entries])?;
        let lib = source(dir.path(), inputs.r, inputs.provider, &catalog.items)?;
        trial(inputs.r, name, &inputs.graph[name], inputs.provider, &lib, &variants::Client::new(&catalog, req))
    };
    let failure = match ordinary() {
        Ok(v) => return Ok(v),
        Err(err) => err,
    };
    let Some(set) = PathSet::find(inputs, order, scope, approved, name, req)? else { return Err(failure) };
    let evidence = set
        .private(inputs, scope, approved, name, req)
        .with_context(|| format!("shared C interface replay after isolated compilation failed ({failure:#})"))?;
    req.shared = Some(set);
    Ok(evidence)
}

pub(super) struct Staged<'a> {
    pub(super) rust: Resolver<'a>,
    pub(super) fixed: Resolver<'a>,
    pub(super) report: Value,
}

impl PathSet {
    pub(super) fn published<'a>(
        &self,
        check: &'a crate::resolve::CallCheck<'_, '_>,
        lib: &Metadata,
        root: &Path,
        labels: &BTreeMap<String, String>,
    ) -> Result<Staged<'a>> {
        let r = check.resolver;
        let rust = r.staged_binding_graph(check.name, check.provider, &lib.rust)?;
        let fixed =
            r.staged_binding_graph(check.name, check.provider, lib.fixed.as_deref().context("missing fixed model")?)?;
        let mut verified = BTreeMap::new();
        for name in &self.via {
            let label = labels.get(name).with_context(|| format!("missing generated binding dependency {name}"))?;
            validate::check_package(root, label, name)?;
            let p = r.shared_dependency(name)?;
            let dir = root.join(label.trim_start_matches("//"));
            let src = dir.join("src");
            ensure!(src.join("lib.rs").is_file(), "missing Rust binding control for {name}");
            let data = crate::identity::rust_control(&src, &ident(name), p, r)?;
            let src = data.as_ref().map_or(src, |d| d.path().join("src"));
            for (view, resolver) in [("variadic", &rust), ("fixed", &fixed)] {
                resolver
                    .recompile_binding_user(name, &src)
                    .with_context(|| format!("checking generated {view} dependency {name}"))?;
            }
            validate::check_package(root, label, name)?;
            verified.insert(name, label);
        }
        let mir = check.compare_parent_graph(&rust)?;
        let report = json!({"dependencies":verified,"staged_mir_sha256":mir,"declarations":self.records});
        Ok(Staged { rust, fixed, report })
    }

    pub(super) fn verify(
        &self,
        graph: &Graph,
        proof: &Value,
        client: Option<(&Path, &BTreeMap<String, String>)>,
        replay: Option<&Value>,
    ) -> Result<()> {
        if self.records.is_empty() {
            ensure!(!self.modules.is_empty() && proof["facades"] == json!(self.modules), "changed shared module paths");
        }
        ensure!(
            proof["via"] == json!(self.via) && proof["declarations"] == json!(self.records),
            "changed shared binding paths"
        );
        let mut expected = BTreeMap::new();
        for name in &self.via {
            let p = graph.get(name).context("missing shared dependency")?;
            crate::resources::verify(p)?;
            ensure!(proof["sources"][name] == crate::emit::hash(&p.src)?, "changed shared binding source for {name}");
            if let Some((root, labels)) = client {
                let label = labels.get(name).with_context(|| format!("missing shared binding dependency {name}"))?;
                validate::check_package(root, label, name)?;
                expected.insert(name, label);
            }
        }
        if let Some(replay) = replay {
            ensure!(
                !expected.is_empty()
                    && replay["dependencies"] == json!(expected)
                    && replay["declarations"] == json!(self.records)
                    && replay["staged_mir_sha256"].as_array().is_some_and(|v| v.len() == 2
                        && v.iter().all(|h| h
                            .as_str()
                            .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())))),
                "changed generated shared binding replay"
            );
        }
        Ok(())
    }
}
