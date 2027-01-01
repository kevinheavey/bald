//! A public provider module cannot be narrowed for an arbitrary library.
//! Within a checked application, replay every emitted downstream user
//! against a fresh dependency graph with the projected Rust provider.
//! Keep the ordinary resolver and all of its metadata untouched.
use super::*;

pub(super) const RULE: &str = "application binding re-export";

fn users(
    graph: &Graph,
    order: &[String],
    labels: &BTreeMap<String, String>,
    facades: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut reached = BTreeSet::new();
    for name in order {
        if labels.contains_key(name) && (facades.contains(name) || !graph[name].deps.is_disjoint(&reached)) {
            reached.insert(name.clone());
        }
    }
    reached
}

pub(super) struct Replay<'a, 'g> {
    pub(super) original: &'a Resolver<'g>,
    pub(super) projected: &'a Resolver<'a>,
    pub(super) provider: &'a str,
}

pub(super) fn test_inputs(r: &Resolver<'_>, p: &Package) -> Result<Value> {
    Ok(match r.test_evidence(p)? {
        Some(data) => json!(digest_bytes(&serde_json::to_vec(&data)?)),
        None => Value::Null,
    })
}

impl Replay<'_, '_> {
    pub(super) fn check(&self, name: &str, p: &Package, test: bool) -> Result<Value> {
        let provider = self.provider;
        let direct = p.deps.contains(provider);
        let inspect = || self.original.through_uses(name, p, provider, test);
        let before = if test {
            TestScope::inspect(&ident(name), p, self.original, inspect)?
                .0
                .context("missing re-export test inventory")?
        } else {
            inspect()?
        };
        let after = self.projected.through_uses(name, p, provider, test)?;
        ensure!(before == after, "resolved binding uses changed in test={test}");
        let mut complete = false;
        for row in before.lines() {
            ensure!(!complete, "trailing indirect binding facts");
            let mut fields = row.split('\t');
            match fields.next() {
                Some("complete") if fields.next() == Some(&ident(provider)) && fields.next().is_none() => {
                    complete = true
                }
                Some("unsupported") => bail!("unsupported re-export use {row}"),
                // A caller that lacks its own direct edge has no
                // variadic rewrite, packed-field or pointer adapter.
                Some("private-call" | "variadic" | "expose") if !direct => bail!("requires direct binding edits {row}"),
                Some("record") if !direct && fields.any(|s| s == "packed") => bail!("indirect packed record"),
                Some(
                    "function" | "array" | "inline" | "direct-call" | "record" | "record-trait" | "view" | "constant"
                    | "sentinel" | "alias" | "wrapper" | "core-alias" | "export" | "provider-module",
                ) => {}
                Some("private-call" | "variadic" | "expose") if direct => {}
                _ => bail!("unexpected indirect binding fact {row}"),
            }
        }
        ensure!(complete, "missing indirect inventory");
        let id = ident(name);
        let base = self.original.qualified_mir(&id, p, &p.src, test)?;
        let actual = self.projected.qualified_mir(&id, p, &p.src, test)?;
        ensure!(!base.is_empty(), "empty downstream MIR");
        let allocations = crate::mir_labels::compare(&base, &actual)
            .with_context(|| format!("re-export changed qualified MIR in test={test}"))?;
        let hash = self.original.mir_digest(&id, p, &p.src, test, &base)?;
        let mut proof = json!({"mir_sha256":hash,"renumbered_allocations":allocations,"resolved_uses_sha256":digest_bytes(before.as_bytes())});
        if test {
            let dev = test_inputs(self.original, p)?;
            if !dev.is_null() {
                proof["test_inputs_sha256"] = dev;
            }
        }
        Ok(proof)
    }
}

impl Projection {
    pub(crate) fn review(
        &mut self,
        root: &Path,
        graph: &Graph,
        order: &[String],
        labels: &BTreeMap<String, String>,
        r: &Resolver<'_>,
        provider: &str,
    ) -> Result<BTreeMap<String, String>> {
        let mut refused = BTreeMap::new();
        self.downstream.clear();
        if self.facades.is_empty() {
            return Ok(refused);
        }
        let reached = users(graph, order, labels, &self.facades);
        if reached.is_empty() {
            return Ok(refused);
        }
        let mut projected = graph.clone();
        let dir = root.join(self.label.trim_start_matches("//"));
        let rust = if self.report["bindings"].get("rust_sha256").is_some() { "rust" } else { "src" };
        projected.get_mut(provider).context("unknown re-export provider")?.src = dir.join(rust);
        let projected = Resolver::for_binding_replay(&projected, r)?;
        let replay = Replay { original: r, projected: &projected, provider };
        let mut blocked = BTreeSet::new();
        for name in order.iter().filter(|n| reached.contains(*n)) {
            let p = &graph[name];
            if !p.deps.is_disjoint(&blocked) {
                blocked.insert(name.clone());
                continue;
            }
            let verify = || -> Result<Value> {
                ensure!(
                    p.procedures.is_empty() && !p.test_deps.contains(provider),
                    "procedural or test-only binding path"
                );
                ensure!(!p.deps.contains(provider) || self.allowed.contains(name), "unapproved direct user");
                crate::resources::verify(p)?;
                let source = crate::emit::hash(&p.src)?;
                let library = replay.check(name, p, false)?;
                let test = replay.check(name, p, true)?;
                ensure!(source == crate::emit::hash(&p.src)?, "changed downstream input");
                crate::resources::verify(p)?;
                Ok(json!({"rule":RULE,"classification":"foreign","provider":provider,"provider_label":self.label,
                    "consumer":name,"consumer_label":labels[name],"original_sha256":source,
                    "library":library,"test":test,"limit":"Only the selected application and these resolved uses of the provider module are covered."}))
            };
            match verify() {
                Ok(evidence) => {
                    self.downstream.insert(name.clone(), evidence);
                }
                Err(err) => {
                    blocked.insert(name.clone());
                    refused.insert(name.clone(), format!("{provider} through a public binding module: {err:#}"));
                }
            }
        }
        Ok(refused)
    }

    pub(super) fn verify_downstream(
        &self,
        root: &Path,
        graph: &Graph,
        labels: &BTreeMap<String, String>,
        edits: &BTreeMap<String, Vec<Value>>,
        resolver: &Resolver<'_>,
        provider: &str,
    ) -> Result<()> {
        let modules = self.report["bindings"]["consumers"]
            .as_object()
            .context("missing direct users")?
            .iter()
            .filter(|(_, v)| v.get("provider_modules").is_some())
            .map(|(n, _)| n.clone())
            .collect::<BTreeSet<_>>();
        ensure!(modules == self.facades, "changed module re-exports");
        if modules.is_empty() {
            return Ok(());
        }
        let order = crate::entry::binding_order(graph, &crate::graph::order(graph), |n| labels.contains_key(n));
        for name in users(graph, &order, labels, &modules) {
            ensure!(graph[&name].deps.iter().all(|dep| labels.contains_key(dep)), "incomplete re-export path");
            let record = self.downstream.get(&name).context("unreviewed re-export user")?;
            let evidence = edits
                .get(&name)
                .context("missing downstream edits")?
                .iter()
                .filter(|v| v["rule"] == RULE && v["provider"] == provider);
            ensure!(
                evidence.eq(std::iter::once(record))
                    && record["test"]["test_inputs_sha256"] == test_inputs(resolver, &graph[&name])?
                    && record["provider_label"] == self.label
                    && record["consumer_label"] == labels[&name]
                    && record["original_sha256"] == crate::emit::hash(&graph[&name].src)?,
                "changed downstream re-export evidence for {name}"
            );
            crate::resources::verify(&graph[&name])?;
            super::validate::check_package(root, &labels[&name], &name)?;
        }
        Ok(())
    }
}
