//! Optional unit-test metadata from a package's own locked Cargo graph.
//! Supply missing dev edges or run a separately recorded default-feature
//! check for a broken upstream test. The selected application keeps every
//! normal dependency. Only existing Rattle libraries may be connected
//! to a test target. No rustc metadata enters a Rattle build.
use super::*;
use crate::{
    graph::{Graph, TARGET},
    reports::digest,
};
use anyhow::Context;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::Command,
};

pub(crate) mod gated;
mod shared;
mod unified;

fn origin(p: &Package) -> &Path {
    p.cargo_source.as_deref().unwrap_or(&p.src)
}

pub struct Inputs {
    externs: BTreeMap<String, PathBuf>,
    dirs: BTreeSet<PathBuf>,
    artifacts: BTreeMap<PathBuf, String>,
    helpers: BTreeMap<String, std::rc::Rc<shared::Helper>>,
    transitive: BTreeMap<String, String>,
    lock: PathBuf,
    // Only present while separately checking a consumer of C bindings.
    // The test helpers keep their full, locked provider. They must never
    // receive the reduced set of declarations meant for the consumer.
    pub(crate) provider: Option<PathBuf>,
    provider_source: Option<PathBuf>,
    pub(crate) gate: Option<gated::Gate>,
    pub evidence: Value,
}

impl Inputs {
    /// Connect a complete set of already translated test imports or leave
    /// the test unresolved. A Cargo alias or feature mismatch must never
    /// silently select a nearby label. The release graph stays unchanged.
    pub(crate) fn translated(
        &self,
        root: &Path,
        graph: &Graph,
        labels: &BTreeMap<String, String>,
    ) -> Result<BTreeMap<String, String>> {
        let mut result = BTreeMap::new();
        if self.gate.is_some() || self.provider.is_some() || self.externs.is_empty() {
            return Ok(result);
        }
        for alias in self.externs.keys() {
            let record = &self.evidence["supplemental_test_dependencies"][alias];
            let mut providers =
                graph.iter().filter(|(name, p)| ident(name) == *alias && record["package_id"] == p.package_id);
            let Some((key, unit)) = providers.next() else { return Ok(BTreeMap::new()) };
            let Some(label) = labels.get(key) else { return Ok(BTreeMap::new()) };
            if providers.next().is_some()
                || unit.test
                || !unit.binaries.is_empty()
                || !unit.blockers.is_empty()
                || unit.script.is_some()
                || !unit.procedures.is_empty()
                || unit.volatile.is_some()
                || record["features"] != json!(unit.features)
                || !(self.helpers.get(alias).is_some_and(|h| h.matches(alias, unit))
                    || (self.transitive.get(alias) == Some(alias)
                        && record["reuse_transitive"]["source_sha256"] == crate::emit::hash(&unit.src)?
                        && record["reuse_transitive"]["build_inputs"] == crate::script::build_inputs(unit)?))
            {
                return Ok(BTreeMap::new());
            }
            let digest = label
                .strip_prefix("//bald_translated/")
                .and_then(|value| value.strip_suffix(&format!("/{alias}")))
                .filter(|v| v.len() == 64 && v.bytes().all(|c| c.is_ascii_hexdigit()))
                .context("invalid translated test label")?;
            let dir = root.join(label.trim_start_matches("//"));
            ensure!(!dir.is_symlink() && crate::emit::hash(&dir)? == digest, "changed translated test helper {alias}");
            result.insert(alias.clone(), label.clone());
        }
        Ok(result)
    }

    pub(crate) fn test_provider(&self) -> Option<(String, PathBuf)> {
        Some((self.gate.as_ref()?.provider.clone(), self.provider.clone()?))
    }
    pub fn verify(&self, p: &Package) -> Result<()> {
        crate::resources::verify(p)?;
        let dir = origin(p).parent().context("missing dev manifest directory")?;
        ensure!(
            self.evidence["package_id"] == p.package_id
                && self.evidence["features"] == json!(p.features)
                && self.evidence["profile"] == p.profile
                && self.evidence["dev_names"] == json!(p.dev_names)
                && self.evidence["normal_dependencies"] == json!(p.deps)
                && self.evidence["workspace_sha256"] == digest(&self.lock.with_file_name("Cargo.toml"))?
                && self.evidence["manifest_sha256"] == digest(&dir.join("Cargo.toml"))?
                && self.evidence["lock_sha256"] == digest(&self.lock)?
                && self.evidence["cargo_source_sha256"] == crate::emit::hash(origin(p))?
                && self.evidence["source_sha256"] == crate::emit::hash(&p.src)?,
            "supplemental test inputs changed"
        );
        for (path, expected) in &self.artifacts {
            ensure!(
                !path.is_symlink() && *expected == digest(path)?,
                "changed supplemental test metadata in {}",
                path.display()
            );
        }
        if let Some(src) = &self.provider_source {
            ensure!(
                crate::emit::hash(src)? == self.evidence["test_binding"]["test_source_sha256"],
                "changed test binding source"
            );
        }
        for helper in self.helpers.values() {
            helper.verify()?;
        }
        Ok(())
    }

    pub fn attach(&self, c: &mut Command, p: &Package) -> Result<()> {
        self.verify(p)?;
        if let Some(gate) = &self.gate {
            let (key, path) = self.test_provider().context("missing feature test provider")?;
            let arg = format!("{}={}", ident(&key), path.display());
            ensure!(
                c.get_args().any(|a| a == "--test") && c.get_args().any(|a| a.to_str() == Some(arg.as_str())),
                "feature test provider cannot replace an overlay"
            );
            c.arg(format!("--cfg=feature={:?}", gate.feature));
        }
        // Only the current compiler's original and overlay directories are
        // in scope here. The private Cargo target is added after selection.
        let search =
            c.get_args().filter_map(|s| s.to_str()?.strip_prefix("dependency=").map(PathBuf::from)).collect::<Vec<_>>();
        for (name, path) in &self.externs {
            let shared;
            let path = if let Some(id) = self.transitive.get(name) {
                shared = search
                    .iter()
                    .map(|dir| dir.join(format!("lib{id}.rmeta")))
                    .find(|f| f.is_file())
                    .with_context(|| format!("missing transitive library {id}"))?;
                &shared
            } else if let Some(helper) = self.helpers.get(name) {
                shared = helper.metadata(c, &self.dirs)?;
                &shared
            } else {
                path
            };
            c.arg("--extern").arg(format!("{name}={}", path.display()));
        }
        for path in &self.dirs {
            c.arg("-L").arg(format!("dependency={}", path.display()));
        }
        Ok(())
    }
}

fn array(v: &Value) -> Result<&[Value]> {
    v.as_array().map(Vec::as_slice).context("expected Cargo array")
}
fn text(v: &Value) -> Result<&str> {
    v.as_str().context("expected Cargo string")
}

struct Edges<'a> {
    roots: BTreeMap<&'a str, &'a Value>,
    provider: Option<&'a Value>,
}

fn edges<'a>(id: &str, p: &Package, local_id: &str, graph: &'a Value, provider: Option<&str>) -> Result<Edges<'a>> {
    ensure!(graph["version"] == 1, "unknown dev unit graph format");
    let units = array(&graph["units"])?;
    let target = origin(p).join("lib.rs");
    let mut selected = None;
    for u in units.iter().filter(|u| {
        u["mode"] == "check"
            && u["platform"] == TARGET
            && u["pkg_id"] == local_id
            && u["target"]["name"] == id
            && u["target"]["kind"] == json!(["lib"])
    }) {
        ensure!(
            u["target"]["src_path"] == json!(target) && u["features"] == json!(p.features),
            "different source or features for the supplemental test graph"
        );
        let mut roots = BTreeMap::new();
        let mut normal = None;
        for edge in array(&u["dependencies"])? {
            let name = text(&edge["extern_crate_name"])?;
            let binding = provider.is_some_and(|n| ident(n) == name);
            if !binding && (!p.dev_names.contains(name) || p.deps.iter().any(|n| ident(n) == name)) {
                continue;
            }
            let index = edge["index"].as_u64().context("missing dependency index")?;
            let d = units.get(usize::try_from(index)?).context("invalid dependency index")?;
            ensure!(
                d["mode"] == "check" && d["platform"] == TARGET && d["target"]["kind"] == json!(["lib"]),
                "expected a unique library dev dependency for {name}"
            );
            if binding {
                ensure!(normal.replace(d).is_none(), "duplicate test binding {name}");
            } else {
                ensure!(roots.insert(name, d).is_none(), "duplicate test dependency {name}");
            }
        }
        if !roots.is_empty() {
            ensure!(provider.is_some() == normal.is_some(), "missing direct binding in test unit");
            ensure!(selected.replace(Edges { roots, provider: normal }).is_none(), "ambiguous supplemental test units");
        }
    }
    selected.context("no matching test unit in locked development graph")
}

// A published package's own Cargo.lock may pin a different release of
// the same provider. Follow the *direct test edge*, not any artifact
// whose target happens to have the right name. The resolver must still
// compare every used declaration and the complete consumer test MIR.
fn binding_source(p: &Package, supplier: &Package, key: &str, unit: &Value) -> Result<PathBuf> {
    let source = Path::new(text(&unit["target"]["src_path"])?);
    let selected = &supplier.package_id;
    let test = text(&unit["pkg_id"])?;
    ensure!(unit["target"]["name"] == ident(key), "different test binding library");
    if selected == test {
        ensure!(source == origin(supplier).join("lib.rs"), "different test binding source");
    } else {
        let (registry, _) = selected.rsplit_once('@').context("non-registry test binding")?;
        ensure!(
            p.registry_dependency()
                && supplier.registry_dependency()
                && test.rsplit_once('@').is_some_and(|(base, v)| base == registry && !v.is_empty())
                && source.is_absolute()
                && source.file_name().is_some_and(|name| name == "lib.rs"),
            "different dependency selected for test binding"
        );
    }
    Ok(source.parent().context("test provider has no source directory")?.to_owned())
}

// Running a rustup shim from a registry package can choose a different
// toolchain than the one pinned by the workspace. Use the compiler and
// Cargo from the same sysroot as the adapter that consumes this metadata.
fn cargo(sysroot: &Path) -> Command {
    let bin = sysroot.join("bin");
    let mut cmd = Command::new(bin.join("cargo"));
    cmd.env("RUSTC", bin.join("rustc")).env("RUSTDOC", bin.join("rustdoc"));
    cmd
}

pub fn capture(id: &str, p: &Package, selected: &Graph, build: &Path, sysroot: &Path) -> Result<Option<Inputs>> {
    capture_graph(id, p, selected, build, sysroot, None, None)
}

pub(crate) fn binding_graph(
    id: &str,
    p: &Package,
    selected: &Graph,
    build: &Path,
    sysroot: &Path,
    provider: &str,
) -> Result<Inputs> {
    ensure!(
        p.deps.len() == 1 && p.deps.contains(provider) && selected[provider].deps.is_empty(),
        "test helpers share additional regular inputs"
    );
    capture_graph(id, p, selected, build, sysroot, Some(provider), None)?
        .context("missing locked C binding test inputs")
}

fn capture_graph(
    id: &str,
    p: &Package,
    selected: &Graph,
    build: &Path,
    sysroot: &Path,
    binding: Option<&str>,
    gate: Option<&gated::Gate>,
) -> Result<Option<Inputs>> {
    if p.test
        || (p.dev_names.is_empty() && gate.is_none())
        || !(p.package_id.starts_with("path+") || p.package_id.starts_with("registry+"))
    {
        return Ok(None);
    }
    let Some(dir) = origin(p).parent() else { return Ok(None) };
    let manifest = dir.join("Cargo.toml");
    if !manifest.is_file() || (p.package_id.starts_with("registry+") && !dir.join("Cargo.lock").is_file()) {
        return Ok(None);
    }
    // When a registry library is the root of its own tests, Cargo gives it
    // a path ID. Require that exact manifest, source target and release.
    let metadata = cargo(sysroot)
        .current_dir(dir)
        .args(["metadata", "--locked", "--offline", "--no-deps", "--format-version=1"])
        .output()?;
    ensure!(
        metadata.status.success(),
        "locked development metadata failed: {}",
        String::from_utf8_lossy(&metadata.stderr)
    );
    let meta: Value = serde_json::from_slice(&metadata.stdout)?;
    let mut matches = array(&meta["packages"])?.iter().filter(|m| m["manifest_path"] == json!(manifest));
    let package = matches.next().context("missing locked test package")?;
    ensure!(matches.next().is_none() && package["source"].is_null(), "unexpected test manifest");
    let local_id = text(&package["id"])?;
    let workspace = PathBuf::from(text(&meta["workspace_root"])?);
    if p.package_id.starts_with("registry+") {
        let release = format!("{}@{}", text(&package["name"])?, text(&package["version"])?);
        ensure!(
            local_id.starts_with("path+")
                && workspace == dir
                && p.package_id.split_once('#').is_some_and(|(_, key)| key == release),
            "registry release differs from local test package"
        );
    } else {
        ensure!(local_id == p.package_id, "different package selected for unit tests");
    }
    let lock = workspace.join("Cargo.lock");
    if !lock.is_file() {
        return Ok(None);
    }
    let stamp = || -> Result<_> {
        crate::resources::verify(p)?;
        Ok((
            digest(&manifest)?,
            digest(&lock)?,
            crate::emit::hash(&p.src)?,
            digest(&workspace.join("Cargo.toml"))?,
            crate::emit::hash(origin(p))?,
        ))
    };
    let before = stamp()?;
    let mut cmd = cargo(sysroot);
    cmd.current_dir(dir).args([
        "check",
        "--locked",
        "--offline",
        "--lib",
        "--tests",
        "--target",
        TARGET,
        "--no-default-features",
    ]);
    if !p.features.is_empty() {
        cmd.arg("--features").arg(p.features.join(","));
    }
    if p.profile["name"] == "release" {
        cmd.arg("--release");
    }
    // rustc records the path of a build script's included files in the
    // crate hash, even for metadata-only builds. Let Cargo name those
    // paths consistently. Comparing the actual resulting bytes still
    // detects a change to the generated source or compiler inputs.
    let profile = if p.profile["name"] == "release" { "release" } else { "dev" };
    cmd.args(["-Ztrim-paths", "--config", &format!("profile.{profile}.trim-paths=\"all\"")]);
    // Cargo 1.100 accepts the unit-graph flags after the other arguments.
    let graph_out = cmd.env("RUSTC_BOOTSTRAP", "1").args(["-Z", "unstable-options", "--unit-graph"]).output()?;
    if !graph_out.status.success() {
        let reason = String::from_utf8_lossy(&graph_out.stderr);
        if p.external
            && reason.contains("--offline")
            && reason.lines().any(|line| {
                line.starts_with("error: no matching package named")
                    || line.starts_with("error: failed to select a version for the requirement")
            })
        {
            // No online resolution or guessed dependency versions. The
            // original policy for an unavailable test graph still applies.
            return Ok(None);
        }
        anyhow::bail!("locked dev graph failed: {reason}");
    }
    let isolated = serde_json::from_slice::<Value>(&graph_out.stdout)?;
    let regular = crate::graph::closure(selected, &p.deps.iter().cloned().collect::<Vec<_>>())?;
    let alignment = if !p.external && binding.is_none() && gate.is_none() {
        let dev = edges(id, p, local_id, &isolated, None)?;
        let request = |extra: &[&str]| -> Result<Value> {
            let output = cargo(sysroot)
                .current_dir(dir)
                .env("RUSTC_BOOTSTRAP", "1")
                .args(cmd.get_args())
                .args(extra)
                .output()?;
            ensure!(
                output.status.success(),
                "locked test feature check failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            Ok(serde_json::from_slice(&output.stdout)?)
        };
        unified::propose(&isolated, &dev.roots, &regular, selected, p, request)?
    } else {
        None
    };
    let graph = alignment.as_ref().map_or(&isolated, unified::Alignment::graph);
    let Edges { roots: wanted, provider: test_unit } = if let Some(gate) = gate {
        gate.edges(id, p, local_id, package, graph, selected)?
    } else {
        edges(id, p, local_id, graph, binding)?
    };
    let provider_source =
        binding.zip(test_unit).map(|(key, unit)| binding_source(p, &selected[key], key, unit)).transpose()?;
    let provider_hash = provider_source.as_deref().map(crate::emit::hash).transpose()?;
    let flags = ["-Zalways-encode-mir=yes", "-Zmir-opt-level=0"];
    let validate = |root: &Path, extra: &[&str]| -> Result<Vec<u8>> {
        let mut check = cargo(sysroot);
        // Never replace an existing macro dynamic library while the release
        // compiler is using it. Both sets of artifacts have distinct lifetimes.
        check
            .current_dir(dir)
            .args(cmd.get_args().take_while(|s| *s != "-Z"))
            .args(extra)
            .arg("--target-dir")
            .arg(root)
            .args(["--message-format=json-render-diagnostics", "-j2"]);
        // Concrete method checks instantiate external generics. Plain
        // metadata may omit exactly the MIR that dispatch inspection needs.
        check.env("RUSTC_BOOTSTRAP", "1");
        if let Some(mut old) = std::env::var_os("CARGO_ENCODED_RUSTFLAGS") {
            if !old.is_empty() {
                old.push("\x1f");
            }
            old.push(flags.join("\x1f"));
            check.env("CARGO_ENCODED_RUSTFLAGS", old);
        } else if let Some(mut old) = std::env::var_os("RUSTFLAGS") {
            old.push(" ");
            old.push(flags.join(" "));
            check.env("RUSTFLAGS", old);
        } else {
            check.arg("--config").arg(format!("target.{TARGET}.rustflags={}", json!(flags)));
        }
        let checked = check.output()?;
        ensure!(checked.status.success(), "locked dev check failed: {}", String::from_utf8_lossy(&checked.stderr));
        Ok(checked.stdout)
    };
    let (checked, unification) = if let Some(alignment) = &alignment {
        let first = validate(&build.join("isolated"), &[])?;
        let next = validate(&build.join("unified"), &alignment.flags())?;
        let evidence = alignment.evidence(&first, &next, selected, build)?;
        (next, Some(evidence))
    } else {
        (validate(build, &[])?, None)
    };
    let mut dirs = BTreeSet::new();
    let mut externs = BTreeMap::new();
    let mut records = BTreeMap::new();
    let mut artifacts = BTreeMap::new();
    let mut metadata = vec![];
    let mut scripts = vec![];
    let mut tested = 0;
    for row in std::str::from_utf8(&checked)?.lines() {
        let a: Value = serde_json::from_str(row)?;
        if gate.is_some() && a["package_id"] == local_id && a["reason"] == "build-script-executed" {
            ensure!(
                ["cfgs", "env", "linked_libs", "linked_paths"]
                    .iter()
                    .all(|k| a[k].as_array().is_some_and(Vec::is_empty)),
                "supplemental feature changed test crate build directives"
            );
        }
        if a["reason"] == "build-script-executed" {
            scripts.push(a);
            continue;
        }
        if a["reason"] != "compiler-artifact" {
            continue;
        }
        if a["profile"]["test"] == true {
            if a["package_id"] == local_id
                && a["target"]["name"] == id
                && a["target"]["src_path"] == json!(origin(p).join("lib.rs"))
                && a["target"]["kind"] == json!(["lib"])
                && a["features"] == json!(p.features)
            {
                tested += 1;
            }
            continue;
        }
        for output in array(&a["filenames"])? {
            let file = PathBuf::from(text(output)?);
            if file.extension().is_none_or(|e| e != "rmeta" && e != "so") {
                continue;
            }
            let Some(parent) = file.parent() else { continue };
            ensure!(
                file.starts_with(build) && file.canonicalize()?.starts_with(build.canonicalize()?),
                "test artifact escaped isolated target"
            );
            if file.extension().is_some_and(|e| e == "so") && a["target"]["kind"] == json!(["proc-macro"]) {
                dirs.insert(parent.to_owned());
                artifacts.insert(file.clone(), digest(&file)?);
                continue;
            }
            if !parent.components().any(|s| s.as_os_str() == TARGET) {
                continue;
            }
            dirs.insert(parent.to_owned());
            artifacts.insert(file.clone(), digest(&file)?);
            metadata.push((a.clone(), file.clone()));
            for (&name, d) in &wanted {
                if a["package_id"] == d["pkg_id"]
                    && a["target"]["name"] == d["target"]["name"]
                    && a["target"]["src_path"] == d["target"]["src_path"]
                    && a["features"] == d["features"]
                {
                    ensure!(
                        externs.insert(name.to_owned(), file.clone()).is_none(),
                        "multiple dev artifacts for {name}"
                    );
                    records.insert(
                        name,
                        json!({"package_id":a["package_id"],"features":a["features"],"metadata_sha256":digest(&file)?}),
                    );
                }
            }
        }
    }
    ensure!(
        tested == 1 && wanted.len() == externs.len() && stamp()? == before,
        "incomplete or stale supplemental dev evidence"
    );
    let mut helpers = BTreeMap::new();
    let mut transitive = BTreeMap::new();
    let mut provider = None;
    let mut binding_record = None;
    if let Some(key) = binding {
        let supplier = &selected[key];
        ensure!(
            regular.len() == 1 && supplier.external && supplier.cargo_source.is_none(),
            "expected one unmodified external provider"
        );
        let edge = test_unit.context("missing test binding edge")?;
        let src = provider_source.as_deref().context("missing test binding source")?;
        ensure!(Some(crate::emit::hash(src)?) == provider_hash, "test binding changed during build");
        let mut matching = metadata.iter().filter(|(a, path)| {
            a["package_id"] == edge["pkg_id"]
                && a["target"]["src_path"] == edge["target"]["src_path"]
                && a["target"]["name"] == ident(key)
                && a["features"] == edge["features"]
                && path.extension().is_some_and(|s| s == "rmeta")
        });
        let (unit, path) = matching.next().context("missing original provider in Cargo test build")?;
        ensure!(matching.next().is_none(), "ambiguous test provider");
        ensure!(
            !wanted.values().any(|u| u["pkg_id"] == supplier.package_id || u["pkg_id"] == edge["pkg_id"]),
            "provider is also a test-only import"
        );
        binding_record = Some(json!({"crate":ident(key),"package_id":supplier.package_id,"features":unit["features"],
            "test_package_id":unit["package_id"],"test_source_sha256":provider_hash,
            "selected_features":supplier.features,"source_sha256":crate::emit::hash(&supplier.src)?,
            "metadata_sha256":digest(path)?}));
        provider = Some(path.clone());
    }
    let mut builder = shared::Builder::new(p, selected, &regular, &meta, graph, &metadata, &scripts)?;
    for (&name, u) in &wanted {
        if let Some(key) = regular.iter().find(|key| selected[*key].package_id == u["pkg_id"]) {
            let library = &selected[key];
            let target = ident(key);
            ensure!(
                u["target"]["src_path"] == json!(origin(library).join("lib.rs"))
                    && u["target"]["name"] == target
                    && array(&u["features"])?.iter().all(|f| library.features.iter().any(|s| s == f)),
                "test import {name} has different inputs from the selected transitive library"
            );
            records.get_mut(name).unwrap()["reuse_transitive"] = json!({
                "name":target,"features":library.features,"source_sha256":crate::emit::hash(&library.src)?,
                "build_inputs":crate::script::build_inputs(library)?});
            transitive.insert(name.to_owned(), target);
        } else if binding.is_none()
            && let Some(helper) = builder.prepare(u)?
        {
            records.get_mut(name).unwrap()["shared"] = helper.evidence()?;
            dirs.insert(helper.search_root().to_owned());
            helpers.insert(name.to_owned(), helper);
        }
    }
    let mut hashes = artifacts.values().collect::<Vec<_>>();
    hashes.sort();
    let inventory = crate::reports::digest_bytes(&serde_json::to_vec(&hashes)?);
    let mut inputs = Inputs {
        externs,
        dirs,
        artifacts,
        helpers,
        transitive,
        lock,
        provider,
        provider_source,
        gate: None,
        evidence: json!({"package_id":p.package_id,"test_package_id":local_id,"features":p.features,"manifest_sha256":before.0,"lock_sha256":before.1,
        "profile":p.profile,"dev_names":p.dev_names,"normal_dependencies":p.deps,"workspace_sha256":before.3,
        "source_sha256":before.2,"cargo_source_sha256":before.4,"rustflags_added":flags,"trim_paths":"all","artifacts_sha256":inventory,"supplemental_test_dependencies":records,
        "test_binding":binding_record}),
    };
    if let Some(record) = unification {
        inputs.evidence["workspace_unification"] = record;
    }
    Ok(Some(inputs))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{graph, resolve::Resolver};
    use std::fs;

    #[test]
    fn test_binding_follows_the_direct_release_in_the_same_registry() -> Result<()> {
        let mut p = Package {
            external: true,
            src: "/input/app/src".into(),
            package_id: "registry+https://example.org#index@1.2.3".into(),
            deps: BTreeSet::from(["sys".to_owned()]),
            dev_names: BTreeSet::from(["helper".to_owned()]),
            ..Default::default()
        };
        let supplier = Package {
            external: true,
            src: "/input/sys-1.2.3/src".into(),
            package_id: "registry+https://example.org#sys@1.2.3".into(),
            ..Default::default()
        };
        let unit = |name, id, dir| {
            json!({
                "mode":"check","platform":TARGET,"pkg_id":id,"features":[],
                "target":{"kind":["lib"],"name":name,"src_path":format!("/input/{dir}/src/lib.rs")}
            })
        };
        let test = unit("sys", "registry+https://example.org#sys@1.2.2", "sys-1.2.2");
        let mut root = unit("app", "local", "app");
        root["dependencies"] = json!([{"extern_crate_name":"sys","index":2},{"extern_crate_name":"helper","index":3}]);
        let mut graph = json!({"version":1,"units":[root,
            unit("sys",&supplier.package_id,"sys-1.2.3"),test,unit("helper","helper","helper")]});
        let selected = edges("app", &p, "local", &graph, Some("sys"))?;
        assert_eq!(selected.provider, Some(&test));
        assert_eq!(binding_source(&p, &supplier, "sys", &test)?, Path::new("/input/sys-1.2.2/src"));
        for id in [
            "registry+https://elsewhere.example.org#sys@1.2.2",
            "registry+https://example.org#other@1.2.2",
            "registry+https://example.org#sys@1.2.3",
            "path+file:///input/sys-1.2.2#1.2.2",
        ] {
            let mut wrong = test.clone();
            wrong["pkg_id"] = json!(id);
            assert!(binding_source(&p, &supplier, "sys", &wrong).is_err());
        }
        graph["units"][0]["dependencies"][0]["extern_crate_name"] = json!("not_sys");
        assert!(edges("app", &p, "local", &graph, Some("sys")).is_err());
        p.external = false;
        assert!(binding_source(&p, &supplier, "sys", &test).is_err());
        Ok(())
    }

    #[test]
    fn isolated_dev_metadata_matches_across_directories_and_detects_changed_output() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::write(root.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['app','helper']")?;
        for (name, deps, source) in [
            (
                "app",
                "[dev-dependencies]\nhelper={path='../helper'}",
                "#[test] fn check(){assert_ne!(helper::VALUE,0);}",
            ),
            ("helper", "", r#"include!(concat!(env!("OUT_DIR"),"/generated.rs"));"#),
        ] {
            let dir = root.join(name);
            fs::create_dir_all(dir.join("src"))?;
            fs::write(
                dir.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nedition='2024'\nversion='1.0.0'\n{deps}"),
            )?;
            fs::write(dir.join("src/lib.rs"), source)?;
        }
        let script = |n| {
            fs::write(
                root.join("helper/build.rs"),
                format!(
                    r#"
            fn main(){{
                let root=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
                std::fs::write(root.join("generated.rs"),"pub const VALUE:u32={n};").unwrap();
            }}"#
                ),
            )
        };
        script(41)?;
        ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        let graph = graph::load(root, &["app".into()], false, &["--release".into()])?;
        let p = &graph["app"];
        let sample = || -> Result<Value> {
            let r = Resolver::new(&graph)?;
            ensure!(r.supply_tests("app", p)?);
            r.check_lints("app", p, &p.src, true)?;
            Ok(r.test_evidence(p)?.unwrap())
        };
        let first = sample()?;
        assert_eq!(first, sample()?);
        script(42)?;
        assert_ne!(first["artifacts_sha256"], sample()?["artifacts_sha256"]);
        Ok(())
    }

    #[test]
    fn transitive_test_import_uses_the_selected_nominal_type() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::write(root.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['outer','inner','ty']")?;
        for (name, deps, source) in [
            (
                "outer",
                "[dependencies]\ninner={path='../inner'}\n[dev-dependencies]\nview={package='ty',path='../ty'}",
                "#[test] fn check(){let _:view::Cell=inner::cell();}",
            ),
            ("inner", "[dependencies]\nty={path='../ty'}", "pub fn cell()->ty::Cell{ty::Cell}"),
            ("ty", "", "pub struct Cell;"),
        ] {
            let d = root.join(name);
            fs::create_dir_all(d.join("src"))?;
            fs::write(
                d.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}"),
            )?;
            fs::write(d.join("src/lib.rs"), source)?;
        }
        ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        let graph = graph::load(root, &["outer".into()], false, &[])?;
        let r = Resolver::new(&graph)?;
        let p = &graph["outer"];
        assert!(r.supply_tests("outer", p)?);
        r.check_lints("outer", p, &p.src, true)?;
        let report = r.test_evidence(p)?.unwrap();
        assert_eq!(report["supplemental_test_dependencies"]["view"]["reuse_transitive"]["name"], "ty");
        let labels = BTreeMap::from([("ty".into(), "unusable for a renamed import".into())]);
        assert!(r.translated_tests(p, root, &labels)?.is_empty());
        let d = root.join("alternate");
        fs::create_dir(&d)?;
        fs::write(d.join("lib.rs"), "pub fn view()->view::Cell{inner::cell()}")?;
        assert!(r.check_lints("outer", p, &d, false).is_err());
        Ok(())
    }

    fn generate_sibling(work: &Path, output: &Path) -> Result<String> {
        use crate::emit;
        fs::write(work.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['subject','fixture-kit','values']")?;
        for (name, deps, code) in [
            (
                "subject",
                "[dependencies]\nvalues={path='../values'}\n[dev-dependencies]\nfixture-kit={path='../fixture-kit'}",
                "pub fn unwrap(x:values::Tag)->u8{x.0} #[test] fn check_fixture(){assert_eq!(unwrap(fixture_kit::make()),37);}",
            ),
            ("fixture-kit", "[dependencies]\nvalues={path='../values'}", "pub fn make()->values::Tag{values::Tag(37)}"),
            ("values", "", "pub struct Tag(pub u8);"),
        ] {
            let dir = work.join(name);
            fs::create_dir_all(dir.join("src"))?;
            fs::write(
                dir.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}\n"),
            )?;
            fs::write(dir.join("src/lib.rs"), code)?;
        }
        ensure!(Command::new("cargo").current_dir(work).args(["generate-lockfile", "--offline"]).status()?.success());
        let graph = graph::load(work, &["subject".into(), "fixture-kit".into()], false, &["--release".into()])?;
        let r = Resolver::new(&graph)?;
        let p = &graph["subject"];
        assert!(r.supply_tests("subject", p)?);
        r.check_lints("subject", p, &p.src, true)?;
        let mut labels = BTreeMap::new();
        for name in ["values", "fixture-kit"] {
            assert!(r.translated_tests(p, output, &labels)?.is_empty());
            let (label, _) = emit::generate(output, name, &graph[name], &labels, &r)?;
            labels.insert(name.to_owned(), label);
        }
        let deps = r.translated_tests(p, output, &labels)?;
        assert_eq!(deps.get("fixture_kit"), Some(&labels["fixture-kit"]));
        let (label, changes) = emit::generate(output, "subject", p, &labels, &r)?;
        let path = output.join(label.trim_start_matches("//"));
        let build = fs::read_to_string(path.join("BUILD.bazel"))?;
        assert!(build.contains(&format!("    deps = [\"//library/std\",\"{}\"],", labels["values"])), "{build}");
        assert!(build.contains(&format!("    test_deps = [\"{}\"],", labels["fixture-kit"])), "{build}");
        assert!(changes.iter().any(|e| e["test_graph"]["rattle_test_dependencies"] == json!(deps)));
        assert!(p.test_deps.is_empty() && !p.deps.contains("fixture-kit"));
        let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
        ensure!(sysroot.status.success());
        let sysroot = String::from_utf8(sysroot.stdout)?;
        let inputs = capture("subject", p, &graph, &work.join("tests"), Path::new(sysroot.trim()))?
            .context("missing independent fixture capture")?;
        for variant in 0..6 {
            let mut other = graph.clone();
            let helper = other.get_mut("fixture-kit").unwrap();
            match variant {
                0 => helper.features.push("extra".into()),
                1 => helper.src = work.join("values/src"),
                2 => helper.deps.clear(),
                3 => helper.package_id.push_str("-other"),
                4 => helper.profile["debug_assertions"] = json!(true),
                _ => helper.edition = "2021".into(),
            }
            assert!(inputs.translated(output, &other, &labels)?.is_empty());
        }
        let mut changed = labels.clone();
        changed.insert("fixture-kit".into(), labels["values"].clone());
        assert!(r.translated_tests(p, output, &changed).is_err());
        Ok(label)
    }

    #[test]
    fn sibling_is_a_separate_checked_test_dependency() -> Result<()> {
        let work = tempfile::tempdir()?;
        generate_sibling(work.path(), work.path())?;
        Ok(())
    }

    #[test]
    #[ignore = "requires the Rattle standard library and Bazel"]
    fn translated_sibling_passes_the_original_test() -> Result<()> {
        let work = tempfile::tempdir()?;
        let (root, _) = crate::staging::workspace()?;
        let label = generate_sibling(work.path(), &root)?;
        let status =
            Command::new("bazel").current_dir(&root).args(["test", "--jobs=2", &format!("{label}:check")]).status()?;
        ensure!(status.success(), "test dependency verification failed");
        let log = fs::read_to_string(
            root.join("bazel-testlogs").join(label.trim_start_matches("//")).join("check/test.log"),
        )?;
        ensure!(log.contains("check_fixture") && log.contains("1 passed, 0 failed"), "{log}");
        Ok(())
    }

    #[test]
    fn path_helper_uses_the_regular_librarys_type_and_workspace_lock() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nresolver='3'\nmembers=['app','common','driver','extra','via','leaf']\n",
        )?;
        for (name, deps, code) in [
            (
                "app",
                "[dependencies]\ncommon={path='../common'}\n[dev-dependencies]\nfixture={package='driver',path='../driver'}\n",
                "pub fn consume(x:common::Tag)->u16{x.0} #[test] fn check(){assert_eq!(consume(fixture::give()),404)}",
            ),
            ("common", "[features]\nmore=[]", "pub struct Tag(pub u16);"),
            (
                "driver",
                "[dependencies]\nrenamed={package='common',path='../common'}\nextra={path='../extra'}\nvia={path='../via'}\nleaf={path='../leaf'}",
                "pub fn give()->renamed::Tag{leaf::check(via::make(extra::VALUE))}",
            ),
            (
                "via",
                "[dependencies]\nsource={package='leaf',path='../leaf'}",
                "pub fn make(n:u16)->source::Tag{source::Tag(n)}",
            ),
            (
                "leaf",
                "[dependencies]\nbase={package='common',path='../common'}",
                "pub use base::Tag; pub fn check(v:Tag)->Tag{v}",
            ),
            ("extra", "", "pub const VALUE:u16=404;"),
        ] {
            let dir = root.join(name);
            fs::create_dir_all(dir.join("src"))?;
            fs::write(
                dir.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}\n"),
            )?;
            fs::write(dir.join("src/lib.rs"), code)?;
        }
        ensure!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        assert!(!root.join("app/Cargo.lock").exists());
        let graph = graph::load(root, &["app".into()], false, &["--release".into()])?;
        let p = &graph["app"];
        let r = Resolver::new(&graph)?;
        assert!(r.check_lints("app", p, &p.src, true).is_err());
        assert!(r.supply_tests("app", p)?);
        r.check_lints("app", p, &p.src, true)?;
        let evidence = r.test_evidence(p)?.unwrap();
        let shared = &evidence["supplemental_test_dependencies"]["fixture"]["shared"];
        assert_eq!(shared["regular"], json!({"renamed":"common"}));
        assert!(shared["other_metadata"]["extra"].is_string());
        let leaf = &shared["nested"]["leaf"];
        assert_eq!(leaf["regular"], json!({"base":"common"}));
        assert_eq!(&shared["nested"]["via"]["nested"]["source"], leaf);
        // The helper cannot change which features the ordinary client sees.
        let mut different = graph.clone();
        different.get_mut("common").unwrap().features.push("more".into());
        let mismatch = Resolver::new(&different)?.supply_tests("app", p).unwrap_err();
        assert!(mismatch.to_string().contains("different inputs"), "{mismatch:#}");
        let mut registry = p.clone();
        registry.external = true;
        registry.package_id = "registry+https://example.invalid/index#app@1.0.1".into();
        assert!(!Resolver::new(&graph)?.supply_tests("app", &registry)?);
        let old = fs::read(root.join("Cargo.lock"))?;
        fs::write(root.join("Cargo.lock"), "changed")?;
        assert!(r.test_evidence(p).is_err());
        fs::write(root.join("Cargo.lock"), old)?;
        r.check_lints("app", p, &p.src, true)?;
        let leaf = root.join("leaf/src/lib.rs");
        let original = fs::read(&leaf)?;
        fs::write(&leaf, "pub struct Other;")?;
        assert!(r.test_evidence(p).is_err());
        fs::write(leaf, original)?;
        r.check_lints("app", p, &p.src, true)?;
        fs::write(root.join("driver/src/lib.rs"), "pub fn changed(){}")?;
        assert!(r.test_evidence(p).is_err());
        Ok(())
    }

    #[test]
    fn locked_dev_edges_are_test_only_and_changes_invalidate_the_record() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        for name in ["src", "helper/src", "leaf/src"] {
            fs::create_dir_all(root.join(name))?;
        }
        let package = |name| format!("[package]\nname='{name}'\nversion='0.1.0'\nedition='2024'\n");
        fs::write(
            root.join("Cargo.toml"),
            format!(
                "[workspace]\nresolver='3'\n{}[features]\nchosen=[]\n[dev-dependencies]\nsupport={{package='helper',path='helper'}}\n",
                package("counts")
            ),
        )?;
        fs::write(
            root.join("helper/Cargo.toml"),
            format!("{}[dependencies]\nleaf={{path='../leaf'}}\n", package("helper")),
        )?;
        fs::write(root.join("leaf/Cargo.toml"), package("leaf"))?;
        fs::write(root.join("helper/src/lib.rs"), "pub fn get()->u8{leaf::VALUE}")?;
        fs::write(root.join("leaf/src/lib.rs"), "pub const VALUE:u8=42;")?;
        let src = root.join("src/lib.rs");
        fs::write(&src, "#[test] fn check(){assert_eq!(support::get(),42)}")?;
        assert!(Command::new("cargo").current_dir(root).args(["generate-lockfile", "--offline"]).status()?.success());
        let flags = ["--features".into(), "chosen".into(), "--release".into()];
        let graph = graph::load(root, &["counts".into()], false, &flags)?;
        let p = &graph["counts"];
        let r = Resolver::new(&graph)?;
        assert!(p.deps.is_empty() && !p.test);
        assert!(r.check_lints("counts", p, &p.src, true).is_err());
        assert!(r.supply_tests("counts", p)?);
        r.check_lints("counts", p, &p.src, true)?;
        let report = r.test_evidence(p)?.unwrap();
        let direct = report["supplemental_test_dependencies"].as_object().unwrap();
        assert_eq!(direct.len(), 1);
        assert!(direct.contains_key("support"));
        assert_eq!(report["features"], json!(["chosen"]));
        let alternate = root.join("alt");
        fs::create_dir(&alternate)?;
        fs::write(alternate.join("lib.rs"), "pub fn accepted()->u8{support::get()}")?;
        r.check_lints("counts", p, &alternate, true)?;
        assert!(r.check_lints("counts", p, &alternate, false).is_err());
        fs::write(alternate.join("lib.rs"), "pub const FAIL:u8=leaf::VALUE;")?;
        assert!(r.check_lints("counts", p, &alternate, true).is_err());
        let mut changed = p.clone();
        changed.features.clear();
        assert!(r.test_evidence(&changed).is_err());
        let mut wrong = p.clone();
        wrong.external = true;
        wrong.package_id = "registry+https://example.invalid/index#counts@0.1.2".into();
        let e = Resolver::new(&graph)?.supply_tests("counts", &wrong).unwrap_err();
        assert!(e.to_string().contains("registry release differs"), "{e:#}");
        let projected = crate::resources::snapshot(p, &root.join("staged"))?;
        let copy = projected.src.join("lib.rs");
        fs::write(&copy, format!("{}\n// projected", fs::read_to_string(&copy)?))?;
        assert!(r.supply_tests("counts", &projected)?);
        r.check_lints("counts", &projected, &projected.src, true)?;
        let evidence = r.test_evidence(&projected)?.unwrap();
        assert_ne!(evidence["cargo_source_sha256"], evidence["source_sha256"]);
        fs::write(&src, "pub const EDITED:bool=true;")?;
        assert!(r.test_evidence(&projected).is_err());
        assert!(r.test_evidence(p).is_err());
        assert!(r.check_lints("counts", p, &p.src, true).is_err());
        Ok(())
    }
}
