//! Numeric trait constants computed from smaller type arguments. Preserve
//! direct constant reads in clients, alongside statically dispatched
//! calculations inside the defining implementation.
mod consumer;
mod imports;
mod provider;
#[cfg(test)]
mod tests;

use crate::{checked_edits::Edits, graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};

pub const MANIFEST: &str = "scalar-values.json";
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
struct Member {
    owner: String,
    name: String,
    method: String,
    ty: String,
    carrier: Option<String>,
}
type Fields = BTreeMap<String, Member>;

pub fn candidate(facts: &str) -> bool {
    facts.lines().any(|s| s.starts_with("value_def\t") && s.split('\t').nth(3) == Some("recursive"))
}

fn inherited(root: &Path, p: &Package, labels: &BTreeMap<String, String>) -> Result<Fields> {
    let mut fields = Fields::new();
    for d in &p.deps {
        let manifest = root.join(labels[d].trim_start_matches("//")).join(MANIFEST);
        if !manifest.try_exists()? {
            continue;
        }
        for (key, mut member) in serde_json::from_slice::<Fields>(&fs::read(manifest)?)? {
            if let Some(old) = fields.get_mut(&key) {
                old.carrier = old.carrier.take().or_else(|| member.carrier.clone());
                member.carrier = member.carrier.or_else(|| old.carrier.clone());
                ensure!(old == &member, "incompatible integer declarations of {key}");
            }
            fields.insert(key, member);
        }
    }
    Ok(fields)
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<Value> {
    let stage = src.parent().context("missing staged package")?;
    let mut fields = inherited(root, p, labels)?;
    let mut edits = Edits::default();
    let targets = fields.keys().cloned().collect::<Vec<_>>().join("\n");
    let input = r.discover_mode(id, p, src, false)?;
    let (tests, scope) = crate::test_scope::TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, true))?;
    let tests = tests.context("calculated integers need test metadata")?;
    if candidate(&input) || candidate(&tests) {
        ensure!(candidate(&input) && candidate(&tests), "integer declaration depends on test configuration");
        for (key, member) in provider::plan(src, &input, &tests, &mut edits)? {
            ensure!(fields.insert(key, member).is_none(), "duplicate integer family");
        }
    }
    ensure!(!fields.is_empty(), "missing calculated integer family");
    let clients = if targets.is_empty() {
        None
    } else {
        let inspect = |test| r.scalar_clients(id, p, src, test, &targets, false);
        Some(consumer::plan(src, id, p, &mut fields, &mut edits, (inspect(false)?, Some(inspect(true)?)))?)
    };
    let mut sites = edits.write(src)?;
    if let Some(c) = &clients {
        sites.extend(c.imports.clean(src, |test| r.scalar_unused(id, p, src, test))?);
    }
    let dispatch = r.check_overlay(crate::resolve::Layer::Scalars, id, p, src, &scope)?;
    if let Some(first) = forwarded {
        first.recheck(p, src, &dispatch)?;
    }
    let client_checks = clients
        .map(|c| c.verify(src, |test, targets| r.scalar_clients(id, p, src, test, targets, true)))
        .transpose()?;
    crate::save_json(&stage.join(MANIFEST), &json!(fields))?;
    Ok(json!({"rule":"recursive integer constants","classification":"experimental",
              "fields":fields,"sites":sites,"client_checks":client_checks,
              "limit":"The provider uses always-inlined static methods for integer calculations. Clients require checked finite domains for compile-time reads. The original public trait surface changes."}))
}

pub fn client(
    root: &Path,
    libraries: &[(&str, &str)],
    externs: &[String],
    search: &str,
    src: &Path,
    r: &Resolver<'_>,
) -> Result<Value> {
    let labels = libraries.iter().map(|&(n, l)| (n.to_string(), l.to_string())).collect::<BTreeMap<_, _>>();
    let p = Package { deps: labels.keys().cloned().collect(), ..Default::default() };
    let mut fields = inherited(root, &p, &labels)?;
    ensure!(!fields.is_empty(), "missing scalar client declarations");
    let targets = fields.keys().cloned().collect::<Vec<_>>().join("\n");
    let main = src.join("main.rs");
    let before = r.scalar_reader(externs, search, &main, &targets, false)?;
    let mut edits = Edits::default();
    let check = consumer::plan(src, "driver_compare", &p, &mut fields, &mut edits, (before, None))?;
    let mut sites = edits.write(src)?;
    sites.extend(check.imports.clean(src, |_| r.scalar_reader_unused(externs, search, &main))?);
    let reads = check.verify(src, |_, keys| r.scalar_reader(externs, search, &main, keys, true))?;
    Ok(json!({"sites":sites,"checked":reads}))
}
