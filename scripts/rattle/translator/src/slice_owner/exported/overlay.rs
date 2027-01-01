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

type Inputs = BTreeMap<String, usize>;

#[derive(Default, Deserialize, PartialEq, Eq)]
struct Provider {
    family: Option<String>,
    #[serde(flatten)]
    keys: super::vector::Queries,
    #[serde(default)]
    shared_inputs: Inputs,
    #[serde(default)]
    key_inputs: Inputs,
}

fn merge(into: &mut Inputs, inputs: Inputs) -> Result<()> {
    for (method, arg) in inputs {
        ensure!(into.insert(method, arg).is_none_or(|old| old == arg), "inconsistent byte input position");
    }
    Ok(())
}

impl Provider {
    fn path(&self) -> &str {
        self.family.as_deref().unwrap_or_default()
    }

    fn owner(&self) -> Result<Option<&str>> {
        self.family.as_deref().map(|id| id.split_once("::").context("invalid byte provider").map(|p| p.0)).transpose()
    }

    fn plan(&self) -> Result<Plan> {
        let mut inputs = self.shared_inputs.clone();
        merge(&mut inputs, self.key_inputs.clone())?;
        Ok(Plan::with_inputs(inputs))
    }
}

// A byte-key table can travel through a different dependency path
// from the nominal byte view. Join verified positions across diamonds
// without letting a key provider claim a second nominal family.
fn imported<'a>(root: &Path, labels: impl Iterator<Item = &'a str>) -> Result<Option<Provider>> {
    let mut family = None;
    let mut inputs = Inputs::new();
    for label in labels {
        let path = root.join(label.trim_start_matches("//")).join(MANIFEST);
        if !path.try_exists()? {
            continue;
        }
        let mut provider: Provider = serde_json::from_slice(&fs::read(path)?)?;
        if provider.family.is_none() {
            ensure!(
                !provider.key_inputs.is_empty()
                    && provider.shared_inputs.is_empty()
                    && provider.keys == Default::default(),
                "invalid independent key metadata"
            );
            merge(&mut inputs, provider.key_inputs)?;
            continue;
        }
        merge(&mut inputs, std::mem::take(&mut provider.key_inputs))?;
        ensure!(family.as_ref().is_none_or(|p| p == &provider), "multiple imported byte families");
        family = Some(provider);
    }
    if !inputs.is_empty() {
        family.get_or_insert_with(Provider::default).key_inputs = inputs;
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
    let inputs = changes.iter().find(|v| v["rule"] == "borrowed byte inputs");
    let keys: Inputs =
        inputs.and_then(|v| v.get("key_inputs")).cloned().map(serde_json::from_value).transpose()?.unwrap_or_default();
    let mut scope = TestScope::default();
    let mut files = Vec::new();
    let mut pending = super::imports::Inventory::default();
    let mut family = if let Some(edit) = local {
        ensure!(imported.as_ref().is_none_or(|p| p.family.is_none()), "multiple public byte families");
        let mut provider: Provider = serde_json::from_value(edit["details"].clone())?;
        ensure!(provider.family.is_some(), "missing public byte family");
        if let Some(imported) = imported {
            merge(&mut provider.key_inputs, imported.key_inputs)?;
        }
        provider.keys.select_receiver(changes)?;
        if let Some(inputs) = inputs {
            provider.shared_inputs = serde_json::from_value(inputs["shared_inputs"].clone())?;
        }
        provider
    } else if let Some(family) = imported {
        let provider = family.owner()?;
        let alias = p.deps.iter().find(|dep| Some(ident(dep).as_str()) == provider).map(|dep| p.extern_name(dep));
        let observe = |test| r.byte_strings(id, p, src, test, "client");
        let mut plan = family.plan()?;
        plan.add(src, &observe(p.test)?, family.path(), &family.keys)?;
        let (other, seen) = TestScope::inspect(id, p, r, || observe(!p.test))?;
        scope = seen;
        if let Some(rows) = other {
            plan.add(src, &rows, family.path(), &family.keys)?;
        }
        if scope.missing.is_empty() && family.family.is_some() {
            pending =
                plan.imports(family.path(), alias.as_deref(), true, |test| r.byte_unused(id, p, src, test, false))?;
        }
        files = plan.rewrite(src, family.path(), alias.as_deref())?;
        family
    } else if !keys.is_empty() {
        Provider::default()
    } else {
        return Ok(None);
    };
    merge(&mut family.key_inputs, keys)?;
    let name = family.owner()?;
    let test_helpers = r.byte_test_helpers(id, p, src, |path, imports, rows| {
        let mut plan = family.plan()?;
        plan.add(path, rows, family.path(), &family.keys)?;
        let alias = imports.iter().find_map(|(k, v)| (Some(v.as_str()) == name).then_some(k.as_str()));
        plan.rewrite(path, family.path(), alias)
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
        "key_inputs":family.key_inputs,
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
    let name = family.owner()?;
    let alias = libraries.iter().find_map(|(id, _)| (Some(*id) == name).then_some(*id));
    let main = src.join("main.rs");
    let mut plan = family.plan()?;
    plan.add(src, &r.byte_string_client(externs, search, &main)?, family.path(), &family.keys)?;
    let files = plan.rewrite(src, family.path(), alias)?;
    if !files.is_empty() {
        crate::script::check_locations(src)?;
    }
    Ok(Some(json!({"family":family.family,"files":files})))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_key_metadata_survives_a_diamond() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        for (label, value) in [
            ("key", json!({"family":null,"key_inputs":{"table::get":1}})),
            ("other", json!({"family":null,"key_inputs":{"table::get":0}})),
            ("view", json!({"family":"wire::Word","shared_inputs":{"wire::from":0}})),
            ("both", json!({"family":"wire::Word","shared_inputs":{"wire::from":0},"key_inputs":{"table::get":1}})),
            ("missing", json!({"family":null})),
            ("confused", json!({"family":null,"key_inputs":{"table::get":1},"query_key":"wire::Word"})),
        ] {
            fs::create_dir(root.join(label))?;
            crate::save_json(&root.join(label).join(MANIFEST), &value)?;
        }
        let key = imported(root, ["//key"].into_iter())?.unwrap();
        assert!(key.owner()?.is_none());
        assert_eq!(key.key_inputs["table::get"], 1);
        for order in [["//key", "//view", "//both"], ["//both", "//view", "//key"]] {
            let merged = imported(root, order.into_iter())?.unwrap();
            assert_eq!(merged.owner()?, Some("wire"));
            assert_eq!(merged.shared_inputs["wire::from"], 0);
            assert_eq!(merged.key_inputs["table::get"], 1);
        }
        for bad in ["//other", "//missing", "//confused"] {
            assert!(imported(root, ["//both", bad].into_iter()).is_err());
        }
        Ok(())
    }
}
