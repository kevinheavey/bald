//! Generate a typed native caller and both implementations of an explicitly
//! requested boundary. Never infer or grant a foreign-code contract.
mod overlay;
mod signature;
#[cfg(test)]
mod tests;

use crate::{
    emit,
    graph::{self, Graph, Package, ident},
    reports,
    resolve::Resolver,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub const NAME: &str = "rt_exports";
const OWNERS: &str = "rt_owners";
pub type Request = BTreeMap<String, BTreeSet<String>>;
pub type Inputs = BTreeMap<String, (PathBuf, String)>;

pub fn capture(graph: &Graph, selected: &BTreeSet<String>) -> Result<Inputs> {
    selected
        .iter()
        .map(|k| {
            let src = &graph[k].src;
            Ok((k.clone(), (src.clone(), emit::hash(src)?)))
        })
        .collect()
}

fn verify_inputs(inputs: &Inputs) -> Result<()> {
    for (name, (path, hash)) in inputs {
        ensure!(emit::hash(path)? == *hash, "changed Rust source tree in {name}");
    }
    Ok(())
}

fn identifier(id: &str) -> Result<()> {
    ensure!(
        id.is_ascii() && !id.starts_with("r#") && syn::parse_str::<syn::Ident>(id).is_ok_and(|i| i == id),
        "expected a simple ASCII identifier, got {id}"
    );
    Ok(())
}
pub fn select(roots: &mut Vec<String>) -> Result<Request> {
    let mut exports = Request::new();
    ensure!(!roots.is_empty(), "export needs PACKAGE::FUNCTION");
    for entry in roots.iter() {
        let (package, item) = entry.split_once("::").context("expected PACKAGE::FUNCTION")?;
        identifier(&ident(package))?;
        identifier(item)?;
        ensure!(exports.entry(package.to_owned()).or_default().insert(item.to_owned()), "duplicate export {entry}");
    }
    *roots = exports.keys().cloned().collect();
    Ok(exports)
}

pub struct Artifact {
    pub label: String,
    roots: BTreeSet<String>,
    debug: bool,
    report: Value,
    sources: Inputs,
    overlay: String,
}

fn verify(root: &Path, label: &str, id: &str) -> Result<()> {
    let hash = label
        .strip_prefix("//bald_translated/")
        .and_then(|rest| rest.strip_suffix(&format!("/{id}")))
        .context("invalid content-addressed export label")?;
    ensure!(hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()), "invalid package digest");
    let path = root.join(label.trim_start_matches("//"));
    ensure!(!path.is_symlink() && emit::hash(&path)? == hash, "changed export package {id}");
    Ok(())
}

impl Artifact {
    pub fn package(&self, root: &Path) -> Package {
        Package {
            src: root.join(self.label.trim_start_matches("//")).join("src"),
            deps: self.roots.clone(),
            profile: json!({"debug_assertions":self.debug}),
            edition: "2024".into(),
            ..Default::default()
        }
    }
    pub fn record(mut self, root: &Path, out: &Path) -> Result<()> {
        verify_inputs(&self.sources)?;
        verify(root, &self.overlay, OWNERS)?;
        for (id, label) in self.report["dependencies"].as_object().context("missing export dependencies")? {
            verify(root, label.as_str().context("missing package label")?, id)?;
        }
        verify(root, &self.label, NAME)?;
        self.report["producer_source"] = emit::forms::package(root, &self.label)?;
        crate::save_json(&out.join("exports.json"), &self.report)?;
        println!("Export sources and checks: {} ({})", out.join("exports.json").display(), self.label);
        Ok(())
    }
}
fn bazel(deps: &BTreeSet<String>, debug: bool) -> String {
    let mut all = vec!["//library/std".to_owned()];
    all.extend(deps.iter().cloned());
    let debug = if debug { "True" } else { "False" };
    format!(
        r#"load("@rules_cc//cc:cc_binary.bzl", "cc_binary")
load("//bazel:rules.bzl", "rattle_exports", "rattle_join", "rattle_library")

rattle_library(
    name = "{NAME}",
    cc_deps = [],
    deps = {all:?},
    debug_assertions = {debug},
    const_eval = True,
)

rattle_exports(name = "exports", crate = ":{NAME}")

cc_binary(
    name = "shared_image",
    linkshared = True,
    linkopts = ["-Wl,-z,nodelete"],
    deps = [":exports"],
)

rattle_join(
    name = "shared",
    crate = ":{NAME}",
    image = ":shared_image",
    o3 = True,
)
"#
    )
}

pub fn build(
    root: &Path,
    graph: &Graph,
    labels: &BTreeMap<String, String>,
    requested: &Request,
    sources: Inputs,
) -> Result<Artifact> {
    ensure!(
        !requested.is_empty() && !graph.keys().any(|n| ident(n) == NAME),
        "missing exports or conflicting producer name"
    );
    let mut roots = BTreeSet::new();
    let mut debug = None;
    let mut entries = BTreeMap::new();
    let mut owners = BTreeMap::new();
    let mut overlays = BTreeMap::new();
    let mut symbols = BTreeSet::new();
    let mut deps = BTreeSet::new();
    let mut caller = String::new();
    let mut control = String::new();
    let mut producer = String::from(
        r#"#![dialect(Rust)]
#![targets("x86_64-linux")]

#[global_allocator]
static HEAP: ::std::alloc::Heap = ::std::alloc::Heap;
"#,
    );
    let mut inputs = BTreeMap::new();
    for (package, functions) in requested {
        let key = graph::root_key(graph, package)?;
        let p = &graph[&key];
        let id = ident(&key);
        identifier(&id)?;
        ensure!(
            !matches!(id.as_str(), "core" | "std" | "alloc") && roots.insert(key.clone()),
            "reserved or duplicate export library {id}"
        );
        ensure!(
            !p.test && p.binaries.is_empty() && !functions.is_empty(),
            "expected an ordinary library and at least one function"
        );
        let assertions = p.profile["debug_assertions"].as_bool().context("missing debug profile")?;
        ensure!(debug.replace(assertions).is_none_or(|v| v == assertions), "multiple export profiles");
        let label = labels.get(&key).context("untranslated export root")?;
        verify(root, label, &id)?;
        deps.insert(label.clone());
        let input = fs::read_to_string(p.src.join("lib.rs"))?;
        inputs.insert(key.clone(), reports::digest_bytes(input.as_bytes()));
        let syntax = syn::parse_file(&input)?;
        let mut replacement = overlay::Replacement::default();
        caller.push_str(&format!("pub mod {id} {{\n"));
        for name in functions {
            identifier(name)?;
            let mut definitions = syntax.items.iter().filter_map(|i| match i {
                syn::Item::Fn(f) if f.sig.ident == name => Some(f),
                _ => None,
            });
            let f = definitions.next().with_context(|| format!("no direct function {id}::{name}"))?;
            ensure!(definitions.next().is_none(), "ambiguous declaration {id}::{name}");
            let binding = signature::generate(&id, f, label).with_context(|| format!("cannot export {id}::{name}"))?;
            ensure!(symbols.insert(binding.report["symbol"].as_str().unwrap().to_owned()), "export symbol collision");
            producer.push_str(&binding.entry);
            control.push_str(&binding.control);
            caller.push_str(&binding.caller);
            replacement.add(f, &binding)?;
            entries.insert(format!("{id}::{name}"), binding.report);
        }
        overlays.insert(key, replacement);
        caller.push_str("}\n");
    }
    let debug = debug.context("missing export profile")?;
    let stage = tempfile::tempdir_in(root)?;
    let dir = stage.path();
    fs::create_dir(dir.join("src"))?;
    fs::write(dir.join("src/lib.rt"), producer)?;
    fs::write(dir.join("BUILD.bazel"), bazel(&deps, debug))?;
    fs::write(dir.join("control.rs"), control)?;
    fs::write(dir.join("caller.rs"), caller)?;
    let resolver = Resolver::new(graph)?;
    resolver
        .check_exports(&roots, &dir.join("control.rs"))
        .context("checking ABI against original Rust definitions")?;
    resolver.check_exports(&BTreeSet::new(), &dir.join("caller.rs")).context("checking Rust caller")?;
    let staged = tempfile::tempdir_in(root)?;
    for (key, replacement) in overlays {
        let id = ident(&key);
        let report = replacement
            .check(staged.path(), &id, &graph[&key], &resolver)
            .with_context(|| format!("checking Rust owner {key}"))?;
        owners.insert(key, report);
    }
    for (key, digest) in &inputs {
        ensure!(reports::digest(&graph[key].src.join("lib.rs"))? == *digest, "changed Rust definition in {key}");
    }
    let mut dependencies = BTreeMap::new();
    let closure = graph::closure(graph, &roots.iter().cloned().collect::<Vec<_>>())?;
    ensure!(closure.iter().eq(sources.keys()), "unexpected export input closure");
    verify_inputs(&sources)?;
    for key in closure {
        let name = ident(&key);
        let label = labels.get(&key).context("missing export dependency")?;
        verify(root, label, &name)?;
        ensure!(dependencies.insert(name, label).is_none(), "duplicate dependency identifier");
    }
    let label = emit::publish(root, NAME, stage)?;
    let overlay = emit::publish(root, OWNERS, staged)?;
    let trees: BTreeMap<_, _> = sources.iter().map(|(k, (_, v))| (k, v)).collect();
    let report = json!({"target":graph::TARGET,"label":label,"roots":roots,"dependencies":dependencies,
        "entry_points":entries,"source_sha256":inputs,
        "trees_sha256":trees,"overlay":{"label":overlay,"owners":owners,"scope":"review-only native callers for the selected Cargo configuration"},
        "status":"Rust type checked and Rattle MIR checked. No verdict on native exports.",
        "requires_review":["C calling convention and deployment image","caller and callee must not unwind across the boundary","borrows, aliasing and valid inputs","inlining and per-call overhead"]});
    Ok(Artifact { label, report, roots, debug, sources, overlay })
}
