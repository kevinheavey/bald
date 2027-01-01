//! Publish byte-string metadata after the earlier Rust transformations.
//! An unchanged intermediate crate still needs to see the same provider
//! as its consumers. Never mix the old and new types in one rustc graph.
use super::consumer::Plan;
use crate::{
    graph::{Package, ident},
    resolve::{Layer, Resolver},
    test_scope::TestScope,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

const MANIFEST: &str = "byte_strings.json";

#[derive(Deserialize, PartialEq, Eq)]
struct Provider {
    family: String,
    #[serde(flatten)]
    keys: super::vector::Queries,
    #[serde(default)]
    shared_inputs: BTreeMap<String, usize>,
}

fn imported<'a>(root: &Path, labels: impl Iterator<Item = &'a str>) -> Result<Option<Provider>> {
    let mut family = None;
    for label in labels {
        let path = root.join(label.trim_start_matches("//")).join(MANIFEST);
        if !path.try_exists()? {
            continue;
        }
        let provider: Provider = serde_json::from_slice(&fs::read(path)?)?;
        ensure!(family.as_ref().is_none_or(|p| p == &provider), "multiple imported byte families");
        family = Some(provider);
    }
    Ok(family)
}

pub(crate) fn apply(
    graph: (&Path, &BTreeMap<String, String>),
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    previous: (Option<&crate::forward::Applied>, Option<&crate::slice_output::Verified>),
    changes: &[Value],
) -> Result<Option<Value>> {
    let (root, labels) = graph;
    let local = changes.iter().find(|v| v["rule"] == "public byte slice carriers");
    let imported = imported(root, p.deps.iter().map(|d| labels[d].as_str()))?;
    let mut scope = TestScope::default();
    let mut files = Vec::new();
    let mut pending = super::imports::Inventory::default();
    let family = if let Some(edit) = local {
        ensure!(imported.is_none(), "multiple public byte families");
        let mut provider: Provider = serde_json::from_value(edit["details"].clone())?;
        provider.keys.select_receiver(changes)?;
        if let Some(inputs) = changes.iter().find(|v| v["rule"] == "borrowed byte inputs") {
            provider.shared_inputs = serde_json::from_value(inputs["shared_inputs"].clone())?;
        }
        provider
    } else if let Some(family) = imported {
        let provider = family.family.split_once("::").context("invalid byte provider")?.0;
        let alias = p.deps.iter().find(|dep| ident(dep) == provider).map(|dep| p.extern_name(dep));
        let observe = |test| r.byte_strings(id, p, src, test, "client");
        let mut plan = Plan::with_inputs(family.shared_inputs.clone());
        plan.add(src, &observe(p.test)?, &family.family, &family.keys)?;
        let (other, seen) = TestScope::inspect(id, p, r, || observe(!p.test))?;
        scope = seen;
        if let Some(rows) = other {
            plan.add(src, &rows, &family.family, &family.keys)?;
        }
        if scope.missing.is_empty() {
            pending =
                plan.imports(&family.family, alias.as_deref(), true, |test| r.byte_unused(id, p, src, test, false))?;
        }
        files = plan.rewrite(src, &family.family, alias.as_deref())?;
        family
    } else {
        return Ok(None);
    };
    let name = family.family.split_once("::").context("invalid byte provider")?.0;
    let test_helpers = r.byte_test_helpers(id, p, src, |path, imports, rows| {
        let mut plan = Plan::with_inputs(family.shared_inputs.clone());
        plan.add(path, rows, &family.family, &family.keys)?;
        let alias = imports.iter().find_map(|(k, v)| (v == name).then_some(k.as_str()));
        plan.rewrite(path, &family.family, alias)
    })?;
    pending.clean(src, &mut files, |test| r.byte_unused(id, p, src, test, true))?;
    let dispatch = r.check_overlay(Layer::ByteStrings, id, p, src, &scope)?;
    if let (Some(before), slices) = previous {
        before.recheck_slices(p, src, &dispatch, slices)?;
    }
    let report = json!({"family":family.family,"query_key":family.keys.query_key,
        "ordered_key":family.keys.ordered_key,"boxed_bytes":family.keys.boxed_bytes,"shared_inputs":family.shared_inputs,
        "owner_comparisons":family.keys.owner_comparisons,
        "text_receiver":family.keys.text_receiver,
        "local":local.is_some(),"files":files,"test_helpers":test_helpers,"missing_test_dependencies":scope.missing});
    let stage = src.parent().context("missing byte consumer stage")?;
    if let Some(edit) = local {
        let loans: super::reborrow::Loans = serde_json::from_value(edit["details"]["vector_loans"].clone())?;
        loans.publish(stage, id)?;
    }
    crate::save_json(&stage.join(MANIFEST), &report)?;
    if files.is_empty() && test_helpers.is_empty() {
        return Ok(None);
    }
    Ok(Some(json!({"rule":"borrowed byte string consumers","classification":"experimental","details":report,
        "limit":"A closed set of Rust-checked consumers. A public byte view is a value with the lifetime of the original borrow."})))
}

pub(crate) fn driver(
    root: &Path,
    libraries: &[(&str, &str)],
    externs: &[String],
    search: &str,
    src: &Path,
    r: &Resolver<'_>,
) -> Result<Option<Value>> {
    let Some(family) = imported(root, libraries.iter().map(|(_, label)| *label))? else { return Ok(None) };
    let name = family.family.split_once("::").context("invalid byte provider")?.0;
    let alias = libraries.iter().find_map(|(id, _)| (*id == name).then_some(*id));
    let main = src.join("main.rs");
    let mut plan = Plan::with_inputs(family.shared_inputs);
    plan.add(src, &r.byte_string_client(externs, search, &main)?, &family.family, &family.keys)?;
    let files = plan.rewrite(src, &family.family, alias)?;
    if !files.is_empty() {
        crate::script::check_locations(src)?;
    }
    Ok(Some(json!({"family":family.family,"files":files})))
}
