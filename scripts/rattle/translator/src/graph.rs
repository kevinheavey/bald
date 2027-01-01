//! Cargo resolves target cfgs, feature unification and renamed dependencies.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
};

pub const TARGET: &str = "x86_64-unknown-linux-gnu";
pub(crate) const BINARY_HOST: &str = "binary entry point requires a native host";
pub type Graph = BTreeMap<String, Package>;
#[derive(Default, Debug, Clone)]
pub struct Package {
    pub src: PathBuf,
    /// The Cargo target is still in the original tree after projection.
    pub cargo_source: Option<PathBuf>,
    /// A selected binary-only package remains a host entry point. Keep
    /// its real Cargo edges even when the binary itself cannot be emitted.
    pub binaries: BTreeSet<PathBuf>,
    pub package_id: String,
    pub external: bool,
    pub edition: String,
    pub features: Vec<String>,
    pub target_features: Vec<String>,
    pub target_env: Option<String>,
    pub deps: BTreeSet<String>,
    /// Original Cargo --extern spelling keyed by the selected package.
    /// All graph edges and Rattle labels keep their canonical names.
    pub aliases: BTreeMap<String, String>,
    pub profile: Value,
    pub test: bool,
    pub test_deps: BTreeSet<String>,
    pub dev_names: BTreeSet<String>,
    pub cargo_env: BTreeMap<String, String>,
    pub resource_root: Option<std::path::PathBuf>,
    /// Originals and staged copies of external inputs for a source overlay.
    pub resource_digests: BTreeMap<PathBuf, String>,
    pub script: Option<crate::script::Output>,
    pub binary_link: Option<crate::script::binary_link::Plan>,
    pub procedures: BTreeMap<String, crate::procedures::Host>,
    pub blockers: BTreeSet<String>,
    /// Only a checked application projection can populate this field.
    pub(crate) volatile: Option<crate::volatile::Projection>,
}

impl Package {
    pub fn extern_name(&self, dep: &str) -> String {
        self.aliases.get(dep).cloned().unwrap_or_else(|| ident(dep))
    }

    /// The check and build graphs name their target crates with underscores.
    pub fn target_aliases(&self) -> BTreeMap<String, &str> {
        self.aliases.iter().map(|(dep, alias)| (ident(dep), alias.as_str())).collect()
    }
    pub fn aliases_match(&self, entry: &Value) -> bool {
        match entry.get("dependency_aliases") {
            None => self.aliases.is_empty(),
            Some(a) => *a == serde_json::json!(self.target_aliases()),
        }
    }

    pub fn registry_dependency(&self) -> bool {
        self.external && self.package_id.starts_with("registry+")
    }
}

fn string(v: &Value) -> Result<&str> {
    v.as_str().context("missing string in Cargo metadata")
}
fn array(v: &Value) -> Result<&[Value]> {
    v.as_array().map(Vec::as_slice).context("missing array in Cargo metadata")
}

pub fn select(cmd: &mut Command, roots: &[String], flags: &[String]) {
    if roots.is_empty() {
        cmd.arg("--workspace");
    } else {
        for root in roots {
            cmd.arg("-p").arg(root);
        }
    }
    cmd.args(flags);
}

pub fn load(repo: &Path, roots: &[String], test: bool, flags: &[String]) -> Result<Graph> {
    Ok(resolve(repo, roots, test, flags)?.0)
}

pub fn resolve(repo: &Path, roots: &[String], test: bool, flags: &[String]) -> Result<(Graph, Value)> {
    resolve_with(Command::new("cargo"), repo, roots, test, flags)
}

// Reachability disables incremental compilation for both captures.
// Query the identical profile when constructing or replaying the graph,
// including if the surrounding test suite uses incremental builds.
pub(crate) fn reach(repo: &Path, roots: &[String], flags: &[String]) -> Result<(Graph, Value)> {
    let mut cmd = Command::new("cargo");
    cmd.env("CARGO_INCREMENTAL", "0");
    resolve_with(cmd, repo, roots, false, flags)
}

fn resolve_with(
    mut cmd: Command,
    repo: &Path,
    roots: &[String],
    test: bool,
    flags: &[String],
) -> Result<(Graph, Value)> {
    cmd.current_dir(repo).env("RUSTC_BOOTSTRAP", "1").args([
        if test { "test" } else { "build" },
        "--locked",
        "-Z",
        "unstable-options",
        "--unit-graph",
        "--target",
        TARGET,
    ]);
    if test {
        cmd.arg("--lib");
    }
    select(&mut cmd, roots, flags);
    let data = cmd.output()?;
    ensure!(data.status.success(), "Cargo unit graph: {}", String::from_utf8_lossy(&data.stderr));
    // The unit graph selects names, features and profiles. Metadata supplies
    // package versions and manifest paths, including those of registry units.
    // An offline checkout may lack an optional, unselected dependency. In
    // that case, continue with only the information Cargo can attest to.
    let metadata = |flags: &[&str]| {
        Command::new("cargo")
            .current_dir(repo)
            .args(["metadata", "--locked", "--offline", "--format-version=1"])
            .args(flags)
            .output()
    };
    let mut meta = metadata(&["--filter-platform", TARGET])?;
    if !meta.status.success() {
        eprintln!("Cargo could not supply offline dependency metadata. Only workspace metadata will be used.");
        meta = metadata(&["--no-deps"])?;
    }
    ensure!(meta.status.success(), "Cargo inventory: {}", String::from_utf8_lossy(&meta.stderr));
    let inventory = serde_json::from_slice(&data.stdout)?;
    let mut graph = parse(&serde_json::from_slice(&meta.stdout)?, &inventory)?;
    let (features, environment) = target_settings(repo)?;
    for p in graph.values_mut() {
        p.target_features.clone_from(&features);
        p.target_env = Some(environment.clone());
    }
    Ok((graph, inventory))
}

// Query Cargo itself so target tables, cfg tables, environment precedence
// and encoded rustflags are resolved by the same tool as the unit graph.
fn target_settings(repo: &Path) -> Result<(Vec<String>, String)> {
    let query = |cmd: &mut Command| -> Result<BTreeSet<String>> {
        let out = cmd.current_dir(repo).args(["--target", TARGET, "--print=cfg"]).output()?;
        ensure!(out.status.success(), "target cfg query failed: {}", String::from_utf8_lossy(&out.stderr));
        Ok(String::from_utf8(out.stdout)?.lines().map(String::from).collect())
    };
    // Bootstrap exposes extra unstable predicates (e.g. x87). Compare like
    // with like, but only emit the features of the stable reference compiler.
    let baseline = query(Command::new("rustc").env("RUSTC_BOOTSTRAP", "1"))?;
    let cargo =
        query(Command::new("cargo").env("RUSTC_BOOTSTRAP", "1").args(["rustc", "--locked", "-Z", "unstable-options"]))?;
    let difference = baseline.symmetric_difference(&cargo).collect::<Vec<_>>();
    ensure!(
        difference.is_empty(),
        "unsupported Cargo target cfg override (check target-feature, target-cpu and rustflags): {difference:?}"
    );
    let stable = query(&mut Command::new("rustc"))?;
    let env = stable.iter().filter_map(|s| s.strip_prefix("target_env=")).collect::<Vec<_>>();
    let [raw] = env.as_slice() else { anyhow::bail!("ambiguous target environment") };
    let environment = serde_json::from_str::<String>(raw)?;
    ensure!(environment == "gnu", "unexpected target environment for {TARGET}");
    Ok((stable.into_iter().filter(|s| s.starts_with("target_feature=")).collect(), environment))
}

fn parse(meta: &Value, units: &Value) -> Result<Graph> {
    ensure!(units["version"] == 1, "unknown Cargo unit graph format");
    let members = array(&meta["workspace_members"])?.iter().map(string).collect::<Result<BTreeSet<_>>>()?;
    let mut names = BTreeMap::new();
    let mut packages = BTreeMap::new();
    let mut kinds = BTreeMap::<_, BTreeSet<_>>::new();
    for p in array(&meta["packages"])? {
        let n = string(&p["name"])?;
        let id = string(&p["id"])?;
        ensure!(packages.insert(id, p).is_none(), "duplicate Cargo package ID {id}");
        if !members.contains(id) {
            continue;
        }
        names.insert(id, n);
        for d in array(&p["dependencies"])? {
            let alias = ident(d["rename"].as_str().unwrap_or(string(&d["name"])?));
            let kind = d["kind"].as_str().unwrap_or("normal");
            if kind != "build" {
                kinds.entry((n, alias)).or_default().insert(kind);
            }
        }
    }
    let mut graph = Graph::new();
    let units = array(&units["units"])?;
    ensure!(names.len() == members.len(), "missing workspace member in Cargo inventory");
    // Use the actual target name for non-member libraries. Distinct units
    // with the same crate name cannot share a Rattle namespace.
    let mut libraries = BTreeSet::new();
    for u in units {
        if u["target"]["kind"][0] == "lib" && u["platform"] == TARGET {
            let id = string(&u["pkg_id"])?;
            names.entry(id).or_insert(string(&u["target"]["name"])?);
            libraries.insert(id);
        }
    }
    for u in units {
        let Some(&name) = names.get(string(&u["pkg_id"])?) else { continue };
        let t = &u["target"];
        let package_id = string(&u["pkg_id"])?;
        let binary = t["kind"][0] == "bin" && !libraries.contains(package_id);
        if (!binary && t["kind"][0] != "lib") || u["platform"] != TARGET {
            continue;
        }
        let mut row = Package {
            package_id: package_id.into(),
            external: !members.contains(package_id),
            test: u["mode"] == "test",
            profile: u["profile"].clone(),
            edition: string(&t["edition"])?.into(),
            features: serde_json::from_value(u["features"].clone())?,
            ..Default::default()
        };
        let path = Path::new(string(&t["src_path"])?);
        row.src = path.parent().context("no source directory")?.to_owned();
        if let Some(package) = packages.get(package_id) {
            for dep in array(&package["dependencies"])? {
                if dep["kind"] == "dev" {
                    row.dev_names.insert(ident(dep["rename"].as_str().unwrap_or(string(&dep["name"])?)));
                }
            }
        }
        if let Some(package) = packages.get(package_id)
            && let (Some(version), Some(manifest)) = (package["version"].as_str(), package["manifest_path"].as_str())
        {
            let dir = Path::new(manifest).parent().and_then(Path::to_str).context("invalid manifest path")?;
            row.resource_root = Some(if row.external { dir.into() } else { string(&meta["workspace_root"])?.into() });
            row.cargo_env.insert("CARGO_MANIFEST_DIR".into(), dir.into());
            row.cargo_env.insert("CARGO_PKG_VERSION".into(), version.into());
            row.cargo_env.insert("CARGO_PKG_NAME".into(), string(&package["name"])?.into());
            row.cargo_env.insert("CARGO_CRATE_NAME".into(), string(&t["name"])?.into());
        }
        if binary {
            let bin = string(&t["name"])?;
            row.cargo_env.insert("CARGO_BIN_NAME".into(), bin.into());
            row.cargo_env.insert("CARGO_CRATE_NAME".into(), ident(bin));
            row.binaries.insert(path.to_owned());
            row.blockers.insert(BINARY_HOST.into());
        } else if !path.ends_with("src/lib.rs") || string(&t["name"])? != ident(name) {
            row.blockers.insert("custom library target".into());
        }
        for edge in array(&u["dependencies"])? {
            let dep = units
                .get(edge["index"].as_u64().context("missing unit index")? as usize)
                .context("invalid unit index")?;
            let id = string(&dep["pkg_id"])?;
            if dep["target"]["kind"][0] == "custom-build" {
                row.blockers.insert(crate::script::PENDING.into());
            } else if dep["target"]["kind"][0] == "proc-macro" && dep["platform"].is_null() {
                let alias = string(&edge["extern_crate_name"])?;
                let tool = crate::procedures::Host::selected(dep)?;
                ensure!(row.procedures.insert(alias.to_owned(), tool).is_none(), "duplicate proc macro {alias}");
                row.blockers.insert(crate::procedures::PENDING.into());
            } else if let Some(&d) = names.get(id) {
                if dep["target"]["kind"][0] != "lib" || dep["platform"] != TARGET {
                    row.blockers.insert(format!("unsupported dependency target: {d}"));
                    continue;
                }
                let alias = string(&edge["extern_crate_name"])?;
                if alias != ident(d) {
                    row.aliases.insert(d.to_owned(), alias.to_owned());
                }
                if row.test
                    && let Some(k) = kinds.get(&(name, alias.to_owned())).or_else(|| kinds.get(&(name, ident(d))))
                    && k.contains("dev")
                {
                    if k.contains("normal") {
                        row.blockers.insert(format!("ambiguous test and normal dependency: {d}"));
                    } else {
                        row.test_deps.insert(d.into());
                    }
                }
                if !row.deps.insert(d.into()) {
                    row.blockers.insert(format!("multiple names for dependency: {d}"));
                }
            } else {
                row.blockers.insert(format!("unsupported {} dependency: {id}", string(&dep["target"]["kind"][0])?));
            }
        }
        let mut taken = row.deps.iter().map(|d| ident(d)).collect::<BTreeSet<_>>();
        taken.extend(row.procedures.keys().cloned());
        taken.insert(ident(name));
        for (dep, alias) in &row.aliases {
            if row.test_deps.contains(dep)
                || !taken.insert(alias.clone())
                || !matches!(row.edition.as_str(), "2018" | "2021" | "2024")
            {
                row.blockers.insert(format!("alias: {dep}"));
            }
        }
        if let Some(old) = graph.get_mut(name) {
            old.blockers.insert(if binary {
                "multiple binary targets in package".into()
            } else {
                "multiple Cargo units for one library".into()
            });
            old.blockers.extend(row.blockers);
            old.binaries.extend(row.binaries);
            old.deps.extend(row.deps);
        } else {
            graph.insert(name.into(), row);
        }
    }
    let mut counts = BTreeMap::new();
    for name in names.values() {
        *counts.entry(ident(name)).or_insert(0) += 1;
    }
    for name in names.values() {
        graph.entry(name.to_string()).or_insert_with(|| Package {
            blockers: BTreeSet::from(["no selected target library".into()]),
            ..Default::default()
        });
    }
    for (name, p) in &mut graph {
        if counts[&ident(name)] > 1 {
            p.blockers.insert("ambiguous crate namespace".into());
        }
    }
    Ok(graph)
}
pub fn ident(name: &str) -> String {
    name.replace('-', "_")
}

// Cargo accepts a registry package name in -p even if its library target
// has a different name. Bind only to the exact selected release.
pub fn root_key(g: &Graph, request: &str) -> Result<String> {
    if g.contains_key(request) {
        return Ok(request.to_owned());
    }
    let versioned = request.rsplit_once('@');
    let mut keys = g.iter().filter(|(_, p)| {
        // Package IDs for path dependencies may omit the package name.
        // Prefer Cargo metadata. A registry ID also identifies the exact
        // release when only workspace metadata is available offline.
        let package = p
            .cargo_env
            .get("CARGO_PKG_NAME")
            .zip(p.cargo_env.get("CARGO_PKG_VERSION"))
            .map(|(n, v)| (n.as_str(), v.as_str()))
            .or_else(|| p.package_id.rsplit_once('#')?.1.rsplit_once('@'));
        package.is_some_and(|(name, version)| match versioned {
            Some(pair) => pair == (name, version),
            None => p.external && request == name,
        })
    });
    let (key, _) = keys.next().with_context(|| format!("unknown Cargo package {request}"))?;
    ensure!(keys.next().is_none(), "multiple library targets for {request}");
    Ok(key.clone())
}

// Keep the first unsatisfied edges as well as the precise reason at each leaf.
pub fn order(graph: &Graph) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut sorted = Vec::new();
    loop {
        let before = sorted.len();
        for (name, p) in graph {
            if p.blockers.is_empty() && p.deps.is_subset(&seen) && seen.insert(name.clone()) {
                sorted.push(name.clone());
            }
        }
        if before == sorted.len() {
            return sorted;
        }
    }
}

pub fn closure(graph: &Graph, roots: &[String]) -> Result<BTreeSet<String>> {
    let mut todo = roots.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(name) = todo.pop() {
        let pkg = graph.get(&name).with_context(|| format!("unknown workspace package {name}"))?;
        if seen.insert(name) {
            todo.extend(pkg.deps.iter().cloned());
        }
    }
    Ok(seen)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn blocked_dependencies_propagate() {
        let mut g = Graph::new();
        for n in ["a", "b", "c"] {
            g.insert(n.into(), Package::default());
        }
        g.get_mut("a").unwrap().deps.insert("c".into());
        g.get_mut("c").unwrap().blockers.insert("external: other".into());
        assert_eq!(order(&g), ["b"]);
        g.get_mut("c").unwrap().blockers.clear();
        assert_eq!(order(&g), ["b", "c", "a"]);
        assert_eq!(closure(&g, &["a".into()]).unwrap().len(), 2);
        assert!(closure(&g, &["typo".into()]).is_err());
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn active_test_edges_and_aliases() -> Result<()> {
        let meta = json!({"workspace_members":["a","b"],"packages":[{"name":"one","id":"a","dependencies":[{"name":"two","kind":"dev"}]},{"name":"two","id":"b","dependencies":[]}]});
        let unit = |id: &str, name: &str| json!({"pkg_id":id,"platform":TARGET,"target":{"kind":["lib"],"name":name,"src_path":"/src/lib.rs","edition":"2024"},"mode":"build","features":[],"dependencies":[]});
        let mut test = unit("a", "one");
        test["mode"] = json!("test");
        test["features"] = json!(["fast"]);
        test["dependencies"] =
            json!([{"index":1,"extern_crate_name":"renamed"},{"index":2,"extern_crate_name":"fixture"}]);
        let input = json!({"version":1,"units":[test,unit("b","two"),unit("external","fixture")]});
        let g = parse(&meta, &input)?;
        assert!(g["one"].test);
        assert!(g["one"].test_deps.contains("two"));
        assert_eq!(g["one"].features, ["fast"]);
        assert!(g["one"].deps.contains("two"));
        assert!(g["one"].blockers.contains("alias: two"));
        assert!(g["one"].deps.contains("fixture"));
        assert!(g["fixture"].external);
        assert_eq!(g["fixture"].package_id, "external");
        assert_eq!(order(&g), ["fixture", "two"]);
        Ok(())
    }
    #[test]
    fn versioned_roots_select_the_exact_cargo_package() -> Result<()> {
        let registry = |version: &str| Package {
            external: true,
            package_id: format!("registry#two-words@{version}"),
            ..Default::default()
        };
        let mut g = Graph::from([
            ("renamed".into(), registry("1.0.1")),
            ("other".into(), registry("1.0.10")),
            (
                "local".into(),
                Package {
                    package_id: "path+file:///src/local#0.1.0".into(),
                    cargo_env: BTreeMap::from([
                        ("CARGO_PKG_NAME".into(), "local".into()),
                        ("CARGO_PKG_VERSION".into(), "0.1.0".into()),
                    ]),
                    ..Default::default()
                },
            ),
        ]);
        assert_eq!(root_key(&g, "two-words@1.0.1")?, "renamed");
        assert_eq!(root_key(&g, "local@0.1.0")?, "local");
        for wrong in ["two-words", "two-words@1.0", "two-words@1.0.2", "renamed@1.0.1", "local@0.1.1"] {
            assert!(root_key(&g, wrong).is_err(), "{wrong}");
        }
        g.insert("duplicate".into(), registry("1.0.1"));
        assert!(root_key(&g, "two-words@1.0.1").is_err());
        Ok(())
    }

    #[test]
    fn registry_closure_and_conflicting_versions() -> Result<()> {
        let meta = json!({"workspace_members":["local"],"packages":[
            {"name":"root","id":"local","dependencies":[]},
            {"name":"external-leaf","id":"registry#leaf@1","version":"1.0.0","manifest_path":"/leaf/Cargo.toml",
              "dependencies":[{"name":"test-helper","rename":"mock-module","kind":"dev"},
                              {"name":"nested","rename":null,"kind":null}]},
            {"name":"root","id":"unused","version":"2.0.0","manifest_path":"/other/Cargo.toml"}
        ]});
        let library = |id: &str, name: &str, deps: Vec<Value>| {
            json!({
                "pkg_id":id,"target":{"name":name,"kind":["lib"],"src_path":format!("/{name}/src/lib.rs"),"edition":"2021"},
                "platform":TARGET,"mode":"build","features":["one"],"dependencies":deps
            })
        };
        let edge = |name: &str, index: usize| json!({"extern_crate_name":name,"index":index});
        let mut units = vec![
            library("local", "root", vec![edge("leaf", 1)]),
            library("registry#leaf@1", "leaf", vec![edge("nested", 2)]),
            library("registry#nested@1", "nested", vec![]),
        ];
        let graph = parse(&meta, &json!({"version":1,"units":units}))?;
        assert_eq!(order(&graph), ["nested", "leaf", "root"]);
        assert_eq!(closure(&graph, &["root".into()])?.len(), 3);
        assert_eq!(graph["nested"].features, ["one"]);
        assert!(!graph["root"].external);
        assert!(graph["leaf"].external);
        assert_eq!(graph["leaf"].cargo_env["CARGO_PKG_NAME"], "external-leaf");
        assert_eq!(graph["leaf"].cargo_env["CARGO_CRATE_NAME"], "leaf");
        assert_eq!(graph["leaf"].cargo_env["CARGO_PKG_VERSION"], "1.0.0");
        assert_eq!(graph["leaf"].resource_root.as_deref(), Some(Path::new("/leaf")));
        assert_eq!(graph["leaf"].dev_names, BTreeSet::from(["mock_module".into()]));
        units.push(library("registry#nested@2", "nested", vec![]));
        let conflict = parse(&meta, &json!({"version":1,"units":units}))?;
        assert!(order(&conflict).is_empty());
        assert!(conflict["nested"].blockers.contains("ambiguous crate namespace"));
        Ok(())
    }
}
