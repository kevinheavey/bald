//! Check the published tree against the in-memory translation decision
//! and all original consumers. Neither the presence nor the contents of
//! a sidecar alone can establish that a package is an approved boundary.
use super::*;

pub(super) fn check_package(root: &Path, label: &str, name: &str) -> Result<()> {
    let dir = root.join(label.trim_start_matches("//"));
    ensure!(
        !dir.is_symlink() && label == format!("//bald_translated/{}/{}", crate::emit::hash(&dir)?, ident(name)),
        "binding package changed for {name}"
    );
    Ok(())
}

impl Projection {
    pub(crate) fn verify(
        &self,
        root: &Path,
        graph: &Graph,
        labels: &BTreeMap<String, String>,
        edits: &BTreeMap<String, Vec<Value>>,
        resolver: &Resolver<'_>,
        provider: &str,
    ) -> Result<()> {
        let p = &graph[provider];
        ensure!(labels.get(provider) == Some(&self.label), "missing or changed binding label");
        check_package(root, &self.label, provider)?;
        let dir = root.join(self.label.trim_start_matches("//"));
        let recorded: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
        let src = if let Some(hash) = recorded.get("rust_sha256") {
            ensure!(*hash == crate::reports::digest(&dir.join("rust/lib.rs"))?, "Rust declarations changed");
            "src/lib.rt"
        } else {
            "src/lib.rs"
        };
        crate::resources::verify(p)?;
        ensure!(
            recorded == self.report["bindings"]
                && provider_stage(&recorded)? == self.stage
                && recorded["target"] == crate::graph::TARGET
                && recorded["crate"] == ident(provider)
                && recorded["package_id"] == p.package_id
                && recorded["features"] == json!(p.features)
                && recorded["edition"] == p.edition
                && recorded["source_sha256"] == crate::reports::digest(&dir.join(src))?
                && recorded["original_sha256"] == crate::emit::hash(&p.src)?
                && recorded["runtime_sha256"] == Runtime::load()?.sha256,
            "binding inputs changed for {provider}"
        );
        self.verify_downstream(root, graph, labels, edits, resolver, provider)?;
        if let Some(entries) = recorded.get("forwarded_consumers") {
            let entries = entries.as_object().context("invalid indirect binding inventory")?;
            ensure!(!entries.is_empty() && !self.facades.is_empty(), "unscoped indirect bindings");
            for (name, proof) in entries {
                let user = graph.get(name).context("missing indirect binding user")?;
                let parents = proof["via"].as_array().context("missing re-export path")?;
                ensure!(
                    proof["test"]["test_inputs_sha256"] == through::test_inputs(resolver, user)?
                        && !user.deps.contains(provider)
                        && !parents.is_empty()
                        && parents.iter().all(|a| a.as_str().is_some_and(|n| user.deps.contains(n)))
                        && proof["original_sha256"] == crate::emit::hash(&user.src)?,
                    "indirect binding inputs changed for {name}"
                );
                crate::resources::verify(user)?;
                if labels.contains_key(name) {
                    let replay = self.downstream.get(name).context("unchecked indirect binding user")?;
                    ensure!(
                        ["library", "test"].iter().all(|mode| proof[*mode] == replay[*mode]),
                        "indirect binding evidence changed for {name}"
                    );
                }
            }
        }
        let registry = packed::verify(&dir, &recorded, &self.packed)?;
        let consumers = recorded["consumers"].as_object().context("missing binding consumers")?;
        ensure!(!self.allowed.is_empty() && consumers.keys().eq(self.allowed.iter()), "binding consumers changed");
        let indirect = consumers
            .iter()
            .filter(|(_, r)| r.get("private_calls").is_some())
            .map(|(name, _)| name.clone())
            .collect::<BTreeSet<_>>();
        ensure!(indirect == self.indirect, "private C pointer consumers changed");
        for (name, record) in consumers {
            let user = &graph[name];
            crate::resources::verify(user)?;
            let checks = &record["checks"];
            ensure!(
                self.shared.contains_key(name) == checks.get("shared_records").is_some(),
                "shared binding evidence changed for {name}"
            );
            if let Some(path) = self.shared.get(name) {
                let client = labels.contains_key(name).then_some((root, labels));
                path.verify(graph, &checks["shared_records"], client, None)?;
            }
            ensure!(
                user.deps.contains(provider) && checks["original_sha256"] == crate::emit::hash(&user.src)?,
                "binding consumer changed for {name}"
            );
            if let Some(dev) = resolver.test_evidence(user)? {
                let binding = &dev["test_binding"];
                if !binding.is_null() {
                    ensure!(
                        binding["package_id"] == p.package_id
                            && binding["source_sha256"] == recorded["original_sha256"]
                            && binding["selected_features"] == recorded["features"]
                            && binding["mir_sha256"] == checks["mir_sha256"][1],
                        "binding test evidence changed for {name}"
                    );
                }
            }
        }
        for (name, label) in labels {
            if graph[name].deps.contains(provider) {
                ensure!(self.allowed.contains(name), "unreviewed binding consumer {name}");
                check_package(root, label, name)?;
                if self.packed.contains(name) {
                    packed::verify_consumer(
                        registry.as_ref().context("missing packed bindings")?,
                        &root.join(label.trim_start_matches("//")),
                    )?;
                }
                if self.indirect.contains(name) {
                    let package = root.join(label.trim_start_matches("//"));
                    let build = fs::read_to_string(package.join("BUILD.bazel"))?;
                    ensure!(
                        build.lines().any(|line| line.starts_with("    cc_deps = [")),
                        "missing C pointer adapter for {name}"
                    );
                }
                if let Some(client) = self.specializations.as_ref().and_then(|m| m.clients.get(name)) {
                    let dir = root.join(label.trim_start_matches("//"));
                    let mut calls: Value = serde_json::from_slice(&fs::read(dir.join(CALLS))?)?;
                    ensure!(
                        self.shared.contains_key(name) == calls.get("shared_records").is_some(),
                        "missing or unexpected generated record replay for {name}"
                    );
                    if let Some(path) = self.shared.get(name) {
                        path.verify(
                            graph,
                            &consumers[name]["checks"]["shared_records"],
                            Some((root, labels)),
                            Some(&calls["shared_records"]),
                        )?;
                    }
                    ensure!(
                        calls["provider"] == provider
                            && calls["provider_label"] == self.label
                            && calls["consumer"] == name.as_str()
                            && calls["package_id"] == graph[name].package_id
                            && calls["output_sha256"] == crate::emit::hash(&dir.join("src"))?
                            && calls.get("consumer_label").is_none(),
                        "changed variadic call record for {name}"
                    );
                    let sites = calls["sites"].as_array().context("missing specialized call sites")?;
                    let imports = sites.iter().filter_map(|s| s["import"].as_str()).collect::<BTreeSet<_>>();
                    ensure!(
                        imports == client.aliases.values().map(String::as_str).collect(),
                        "unexpected variadic imports for {name}"
                    );
                    calls["consumer_label"] = json!(label);
                    let checked = edits.get(name).context("missing variadic call checks")?;
                    let checked = checked.iter().filter(|e| e["rule"] == CALL_RULE);
                    ensure!(
                        checked.eq(std::iter::once(&calls)),
                        "variadic caller differs from checked package for {name}"
                    );
                }
            }
        }
        Ok(())
    }
}
