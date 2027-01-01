//! A binary-only package is a terminal target. It can depend on the
//! translated libraries, but it must never be replayed as a library.
mod allocator;
#[cfg(test)]
mod tests;

use crate::{
    emit,
    graph::{self, Package, ident},
    resolve::Resolver,
    support, system,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

pub(super) fn candidate(p: &Package) -> bool {
    !p.binaries.is_empty() && p.blockers.len() == 1 && p.blockers.contains(graph::BINARY_HOST)
}

// A binary is not a library metadata supplier. Include it last when
// collecting and checking consumers of a projected C interface, without
// changing the topological order used to generate the libraries.
pub(crate) fn binding_order(
    graph: &graph::Graph,
    libraries: &[String],
    selected: impl Fn(&str) -> bool,
) -> Vec<String> {
    let ready = libraries.iter().collect::<std::collections::BTreeSet<_>>();
    let mut result = libraries.to_vec();
    for (name, p) in graph {
        if candidate(p) && selected(name) && p.deps.iter().all(|d| ready.contains(d)) {
            result.push(name.clone());
        }
    }
    result
}

pub(super) fn generate(
    root: &Path,
    name: &str,
    inputs: &graph::Graph,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
    bindings: &BTreeMap<String, crate::bindings::Projection>,
) -> Result<Option<(String, Vec<Value>)>> {
    let p = &inputs[name];
    let id = ident(name);
    ensure!(
        candidate(p)
            && p.binaries.len() == 1
            && p.cargo_env.get("CARGO_BIN_NAME").is_some_and(|target| ident(target) == id)
            && p.binaries.contains(&p.src.join("main.rs"))
            && !p.src.join("lib.rs").try_exists()?
            && !p.src.join("lib.rt").try_exists()?
            && !p.src.join("main.rt").try_exists()?,
        "expected one default binary root"
    );
    ensure!(
        !p.test
            && p.test_deps.is_empty()
            && p.aliases.is_empty()
            && p.procedures.is_empty()
            && p.script.is_none()
            && p.volatile.is_none()
            && p.target_env.as_deref().is_none_or(|env| env == "gnu")
            && matches!(p.edition.as_str(), "2018" | "2021" | "2024")
            && syn::parse_str::<syn::Ident>(&id).is_ok(),
        "unsupported binary configuration"
    );
    crate::resources::verify(p)?;
    // The marker separates executables from library ordering. Once we
    // have checked the target shape it is not itself a failure. Keep a
    // missing dependency as the reason the program could not be emitted.
    if !p.deps.iter().all(|name| labels.contains_key(name)) {
        return Ok(None);
    }
    let stage = tempfile::tempdir_in(root)?;
    let src = stage.path().join("src");
    emit::copy(&p.src, &src)?;
    ensure!(emit::hash(&p.src)? == emit::hash(&src)?, "binary source changed during copy");
    crate::script::check_locations(&src)?;
    let mut changes = crate::script::stage(&src, p, &id, r)?;
    let env = emit::crate_env(&src, p)?;
    let mut deps = vec!["//library/std".to_owned()];
    for key in &p.deps {
        let label = &labels[key];
        let dir = support::checked_package(root, label, &ident(key))?;
        ensure!(
            dir.join(crate::bindings::MANIFEST).try_exists()? == bindings.contains_key(key),
            "binary binding inventory mismatch for {key}"
        );
        deps.push(label.clone());
    }
    let resolve = |test| r.entry(&id, p, &src, test);
    let selection = allocator::capture(&src, &resolve(false)?)?;
    ensure!(
        selection == allocator::capture(&src, &resolve(true)?)?,
        "allocator differs between ordinary and test executables"
    );
    let mut native = "";
    let mut providers = BTreeMap::new();
    let mut calls = None;
    for key in graph::closure(inputs, &[name.to_owned()])? {
        let Some(binding) = bindings.get(&key) else { continue };
        ensure!(labels.get(&key) == Some(&binding.label), "changed native binding for {key}");
        let direct = p.deps.contains(&key);
        if direct {
            ensure!(
                binding.allowed.contains(name),
                "unapproved executable binding for {key}: {}",
                binding.refused.get(name).map_or("no binding checks", String::as_str)
            );
            ensure!(!binding.packed.contains(name), "executable needs a packed field adapter for {key}");
            let check = crate::resolve::CallCheck { resolver: r, name, package: p, provider: &key, source: &src };
            if let Some(change) = binding.specialize_client(&check, None, Some((root, labels)))? {
                ensure!(
                    calls.is_none() && selection.is_none(),
                    "executable variadic calls overlap a process allocator or another adaptation"
                );
                calls = Some(changes.len());
                crate::save_json(&stage.path().join(crate::bindings::CALLS), &change)?;
                changes.push(change);
            }
        }
        providers.insert(key, json!({"label":binding.label,"direct":direct,"stage":binding.stage}));
    }
    if !providers.is_empty() {
        changes.push(json!({"rule":"executable C bindings","classification":"foreign","providers":providers,
            "limit":"Uses the checked declarations of these providers. The C runtime and linked executable remain unproved."}));
        native = "    cc_deps = [],\n    proved = False,\n";
    }
    if let Some(selection) = selection {
        let (library, change) = selection.install(root, &src, p, labels)?;
        deps.push(library);
        crate::save_json(&stage.path().join(system::MANIFEST), &change)?;
        changes.push(change);
        native = "    cc_deps = [],\n    proved = False,\n";
    }
    let rules = if let Some(link) = &p.binary_link {
        let (rules, change) = link.stage(stage.path(), &id)?;
        changes.push(change);
        native = "    cc_deps = [\":link_settings\"],\n    proved = False,\n";
        rules
    } else {
        String::new()
    };
    let debug = if p.profile["debug_assertions"] == false { "False" } else { "True" };
    let build = format!(
        r#"# Generated by bald-rattle. Edit the Cargo source instead.
load("//bazel:rules.bzl", "rattle_binary")
{rules}rattle_binary(
    name = "{id}",
    crate_edition = "{}",
    crate_features = {},
    crate_env = {},
    debug_assertions = {debug},
    const_eval = True,
    o3 = True,
    fallback = False,
{native}    deps = {},
)
"#,
        p.edition,
        json!(p.features),
        json!(env),
        json!(deps)
    );
    fs::write(stage.path().join("BUILD.bazel"), build)?;
    crate::resources::verify(p)?;
    emit::publish_consumer(root, &id, stage, changes, calls).map(Some)
}
