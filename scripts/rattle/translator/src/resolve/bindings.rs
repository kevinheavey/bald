//! Compare the same consumer compiled first against the original
//! dependency, then against just the proposed ABI declarations.
use super::{Package, Resolver, TARGET, checked, ident};
use crate::bindings::{Aliases, View};
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

mod control;
mod expansion;
mod moved;
mod shared;
mod variants;
mod words;
pub(crate) use variants::CallCheck;
pub(crate) use words::call_arguments;

enum Comparison {
    Exact(View),
    DifferentRelease,
}

struct Evidence {
    hash: String,
    relocated: BTreeMap<String, String>,
    allocations: usize,
}

impl Resolver<'_> {
    /// Dev-only libraries can themselves use Rust parts of the supplier.
    /// Keep those libraries as built by Cargo, then check the consumer
    /// against both complete providers before checking the projected one.
    pub(crate) fn binding_tests(&self, name: &str, p: &Package, provider: &str) -> Result<()> {
        if let Some(evidence) = self.test_evidence(p)? {
            let proof = &evidence["test_binding"];
            ensure!(
                proof["crate"] == ident(provider)
                    && proof["package_id"] == self.graph[provider].package_id
                    && proof["source_sha256"] == crate::emit::hash(&self.graph[provider].src)?
                    && proof["mir_sha256"].is_string(),
                "test inputs were not checked against the binding provider"
            );
            return Ok(());
        }
        let inputs = crate::test_scope::dev::binding_graph(
            &ident(name),
            p,
            self.graph,
            &self.dir.path().join("dev-build"),
            &self.sysroot,
            provider,
        )?;
        let path = inputs.provider.clone().context("missing test provider metadata")?;
        let proof = &inputs.evidence["test_binding"];
        let comparison = if proof["test_package_id"] != proof["package_id"] {
            Comparison::DifferentRelease
        } else {
            Comparison::Exact(View::Rust)
        };
        self.tests.borrow_mut().insert(p.src.clone(), inputs);
        let result = self.compare_bindings(name, p, provider, (self, &path), true, comparison);
        let mut cache = self.tests.borrow_mut();
        match result {
            Ok(Evidence { hash, relocated, allocations }) => {
                let proof = &mut cache.get_mut(&p.src).context("missing test evidence")?.evidence["test_binding"];
                proof["mir_sha256"] = serde_json::json!(hash);
                proof["direct_call_moves"] = serde_json::json!(relocated);
                if allocations != 0 {
                    proof["renumbered_allocations"] = allocations.into();
                }
                Ok(())
            }
            Err(err) => {
                cache.remove(&p.src);
                Err(err)
            }
        }
    }

    pub(crate) fn binding_source(&self, name: &str, p: &Package) -> Result<Option<crate::bindings::Bodies>> {
        let id = ident(name);
        let evidence = self.inspect_with(&id, p, &p.src, false, &["--bald-supplier"])?;
        crate::bindings::Bodies::parse(&id, &evidence)
    }

    pub(crate) fn binding_uses(&self, name: &str, p: &Package, provider: &str, test: bool) -> Result<String> {
        self.inspect_with(&ident(name), p, &p.src, test, &["--bald-bindings", &ident(provider)])
    }

    pub(crate) fn through_uses(&self, name: &str, p: &Package, provider: &str, test: bool) -> Result<String> {
        let id = ident(provider);
        let path = self.original_metadata(&id, &self.graph[provider])?;
        self.inspect_with(
            &ident(name),
            p,
            &p.src,
            test,
            &["--bald-binding-through", &id, path.to_str().context("non-Unicode provider path")?],
        )
    }

    /// Only the packed overlay should see the revised field types.
    /// All original HIR, MIR and ABI checks still use the full provider.
    pub(crate) fn install_packed_binding(&self, name: &str, metadata: &Path) -> Result<()> {
        let dir = self.dir.path().join("packed");
        std::fs::create_dir_all(&dir)?;
        let dest = dir.join(format!("lib{}.rmeta", ident(name)));
        let stage = tempfile::NamedTempFile::new_in(&dir)?;
        std::fs::copy(metadata, stage.path())?;
        stage.persist(dest)?;
        Ok(())
    }

    pub(crate) fn binding_metadata(&self, name: &str, source: &Path, lib: &Path) -> Result<()> {
        self.binding_view(name, source, lib, View::Rust)
    }

    pub(crate) fn binding_view(&self, name: &str, source: &Path, lib: &Path, view: View) -> Result<()> {
        let p = &self.graph[name];
        // A checked dependency can already carry the variadic Rust
        // declaration through its packed overlay. Loading a fixed model
        // directly in that same compilation must not give two different
        // crate hashes the same StableCrateId. Keep nominal types from
        // the two views distinct. A caller mixing them must still fail.
        let identity = match view {
            View::Rust => "-Cmetadata=bald_binding_trial",
            View::Rattle => "-Cmetadata=bald_binding_fixed",
        };
        // A projected function must use the same overflow and debug
        // settings as the Rust crate it came from.
        let mut cmd = Command::new("rustc");
        super::configure_cargo(&mut cmd, p);
        Self::dispatch_metadata(
            cmd.args([
                "--edition",
                &p.edition,
                "--target",
                TARGET,
                "--crate-name",
                &ident(name),
                "--crate-type=lib",
                identity,
                "--deny=improper_ctypes",
            ])
            .arg(source),
            lib,
        )
    }

    /// Check the binding's entire original import set and qualified MIR.
    /// Then resolve the final descriptor calls with exactly one dependency
    /// changed, first the full crate and then the installed declarations.
    pub(crate) fn descriptor_binding_pair(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        supplier: &str,
    ) -> Result<[String; 2]> {
        let providers = p.deps.iter().filter(|k| ident(k) == supplier).collect::<Vec<_>>();
        let [provider] = providers.as_slice() else {
            bail!("expected one direct descriptor constant provider");
        };
        let full = self.original_metadata(supplier, &self.graph[*provider])?;
        let projected = self.dir.path().join("packed").join(format!("lib{supplier}.rmeta"));
        ensure!(projected.is_file(), "missing projected descriptor constant provider");
        self.check_bindings(id, p, provider, &projected, test, View::Rust)?;
        let inspect = |metadata: &Path| {
            let mut probe = self.driver()?;
            probe.args(["--bald-discover", "--sysroot"]).arg(&self.sysroot);
            checked(&mut self.staged_supplier(id, p, src, test, probe, Some((provider, metadata)))?)
        };
        Ok([inspect(&full)?, inspect(&projected)?])
    }

    pub(crate) fn check_bindings(
        &self,
        name: &str,
        p: &Package,
        provider: &str,
        path: &Path,
        test: bool,
        view: View,
    ) -> Result<(String, usize)> {
        self.compare_projection(name, p, provider, (self, path), test, view)
    }

    pub(crate) fn compare_projection(
        &self,
        name: &str,
        p: &Package,
        provider: &str,
        projected: (&Resolver<'_>, &Path),
        test: bool,
        view: View,
    ) -> Result<(String, usize)> {
        self.compare_bindings(name, p, provider, projected, test, Comparison::Exact(view))
            .map(|e| (e.hash, e.allocations))
    }

    fn compare_bindings(
        &self,
        name: &str,
        p: &Package,
        provider: &str,
        (projected, path): (&Resolver<'_>, &Path),
        test: bool,
        comparison: Comparison,
    ) -> Result<Evidence> {
        ensure!(p.deps.contains(provider), "binding check requires an actual dependency");
        let id = ident(name);
        let configure = |cmd: &mut Command| -> Result<()> {
            projected.configure_supplier(cmd, &id, p, &p.src, Some((provider, path)))?;
            if test {
                projected.with_tests(cmd, p)?;
            }
            Ok(())
        };
        let mut probe = self.driver()?;
        probe.args(["--bald-bindings", &ident(provider), "--sysroot"]).arg(&self.sysroot);
        configure(&mut probe)?;
        let after = checked(&mut probe)?;
        let expected = self.binding_uses(name, p, provider, test)?;
        let relocated = match comparison {
            Comparison::DifferentRelease => moved::paths(&ident(provider), &expected, &after)?,
            Comparison::Exact(view) => {
                let expected = match view {
                    View::Rust => expected,
                    View::Rattle => fixed_imports(&expected, &Aliases::new())?.0,
                };
                if expected != after {
                    let a = expected.lines().collect::<BTreeSet<_>>();
                    let b = after.lines().collect::<BTreeSet<_>>();
                    let first = |t: Option<&&str>| t.copied().unwrap_or("(none)").chars().take(256).collect::<String>();
                    bail!(
                        "resolved declarations changed for {name} in test={test}, first lost {:?}, first added {:?}",
                        first(a.difference(&b).next()),
                        first(b.difference(&a).next())
                    );
                }
                BTreeMap::new()
            }
        };
        let before = self.qualified_mir(&id, p, &p.src, test)?;
        let mut cmd = self.qualified_command(&p.src, "diagnostics")?;
        configure(&mut cmd)?;
        let updated = checked(&mut cmd)?;
        ensure!(!before.is_empty(), "empty MIR for {name} in test={test}");
        let allocations = if relocated.is_empty() {
            crate::mir_labels::compare(&before, &updated)
                .with_context(|| format!("qualified MIR changed for {name} in test={test}"))?
        } else {
            moved::check(&before, &updated, &relocated)?;
            0
        };
        Ok(Evidence { hash: self.mir_digest(&id, p, &p.src, test, &before)?, relocated, allocations })
    }
}

/// The one permitted change in the second metadata trial. The compiler
/// must see a fixed function whose final parameters match the actual
/// promoted argument types at every original call, in order.
fn fixed_imports(facts: &str, aliases: &Aliases) -> Result<(String, BTreeMap<String, String>)> {
    let mut lines = facts.lines();
    let end = lines.next_back().context("empty declaration list")?;
    ensure!(end.starts_with("complete\t"), "incomplete declaration list");
    let mut rows = std::collections::BTreeSet::new();
    let provider = end.strip_prefix("complete\t").context("missing binding provider")?;
    let mut paths = BTreeMap::new();
    for row in lines {
        let fields = row.split('\t').collect::<Vec<_>>();
        let item = match fields.as_slice() {
            ["variadic", path, name, args, tail, out] => {
                let comma = if tail.is_empty() { "" } else { "," };
                if let Some(alias) = aliases.get(&((*name).to_owned(), (*tail).to_owned())) {
                    let module = if path.is_empty() { provider.to_owned() } else { format!("{provider}::{path}") };
                    ensure!(
                        paths.insert(format!("{module}::{alias}"), format!("{module}::{name}")).is_none(),
                        "ambiguous variadic alias"
                    );
                    format!("linked\t{path}\t{alias}\t{args}{comma}{tail}\t{out}\t{name}")
                } else {
                    format!("function\t{path}\t{name}\t{args}{comma}{tail}\t{out}")
                }
            }
            _ => row.to_owned(),
        };
        ensure!(rows.insert(item), "duplicate specialized foreign name");
    }
    Ok((rows.into_iter().chain([end.to_owned()]).map(|row| row + "\n").collect(), paths))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::project;
    use serde_json::json;
    use std::{collections::BTreeMap, fs};
    #[test]
    fn a_dev_feature_must_preserve_the_actual_binding() -> Result<()> {
        // The normal edge does not select 'extra'. The test helper activates
        // it even if the consumer never mentions the helper in its source.
        for use_helper in [true, false] {
            for value in [17, 18] {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                fs::write(
                    root.join("Cargo.toml"),
                    "[workspace]\nresolver='3'\nmembers=['app','platform_bits','fixture']",
                )?;
                let test = if use_helper { "assert_eq!(fixture::value(),platform_bits::MARK);" } else { "" };
                let app = format!(
                    r#"
pub fn app()->i32{{unsafe{{platform_bits::getpid()}}}}
#[test] fn check(){{ {test} assert_eq!(platform_bits::MARK,17); }}
"#
                );
                let api = format!(
                    r#"
unsafe extern "C" {{pub fn getpid()->i32;}}
#[cfg(not(feature="extra"))] pub const MARK:i32=17;
#[cfg(feature="extra")] pub const MARK:i32={value};
pub fn private_to_helper()->i32{{MARK}}
"#
                );
                for (name, deps, text) in [
                    (
                        "app",
                        "[dependencies]\nplatform_bits={path='../platform_bits'}\n[dev-dependencies]\nfixture={path='../fixture'}",
                        app.as_str(),
                    ),
                    ("platform_bits", "[features]\nextra=[]", api.as_str()),
                    (
                        "fixture",
                        "[dependencies]\nplatform_bits={path='../platform_bits',features=['extra']}",
                        "pub fn value()->i32{platform_bits::private_to_helper()}",
                    ),
                ] {
                    let dir = root.join(name);
                    fs::create_dir_all(dir.join("src"))?;
                    fs::write(dir.join("src/lib.rs"), text)?;
                    fs::write(
                        dir.join("Cargo.toml"),
                        format!("[package]\nname='{name}'\nversion='1.0.0'\nedition='2024'\n{deps}"),
                    )?;
                }
                ensure!(
                    std::process::Command::new("cargo")
                        .current_dir(root)
                        .args(["generate-lockfile", "--offline"])
                        .status()?
                        .success()
                );
                let mut g = crate::graph::load(root, &["app".into()], false, &["--release".into()])?;
                // This synthetic supplier has no registry or network dependency.
                g.get_mut("platform_bits").context("missing platform")?.external = true;
                let r = Resolver::new(&g)?;
                let projected = project(root, &g, &crate::graph::order(&g), &r, "platform_bits");
                let app = &g["app"];
                if value == 17 {
                    let out = projected?.context("missing declarations")?;
                    let evidence = r.test_evidence(app)?.context("missing dev evidence")?;
                    let binding = &evidence["test_binding"];
                    assert_eq!(binding["selected_features"], json!([]));
                    assert_eq!(binding["features"], json!(["extra"]));
                    assert_eq!(
                        binding["mir_sha256"],
                        out.report["bindings"]["consumers"]["app"]["checks"]["mir_sha256"][1]
                    );
                    let labels = BTreeMap::from([("platform_bits".to_owned(), out.label.clone())]);
                    out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits")?;
                    let path = r.tests.borrow()[&app.src].provider.clone().context("missing provider")?;
                    fs::write(path, "stale metadata")?;
                    assert!(out.verify(root, &g, &labels, &BTreeMap::new(), &r, "platform_bits").is_err());
                } else {
                    let error = projected.err().context("changed test-only constant was accepted")?;
                    assert!(format!("{error:#}").contains("resolved declarations changed"), "{error:#}");
                    assert!(r.test_evidence(app)?.is_none());
                }
            }
        }
        Ok(())
    }
}
