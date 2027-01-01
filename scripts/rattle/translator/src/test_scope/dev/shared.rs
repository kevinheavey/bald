//! A test helper can pass a regular dependency's type back to the package
//! under test. The helper built in Cargo's private target then names a
//! distinct crate, even for the exact same source. Rebuild that helper
//! against the caller's actual metadata, including any staged overlays.
use super::*;
use crate::{emit, reports::digest_bytes, resolve::configure_cargo};
use std::{cell::RefCell, fs, rc::Rc};

mod generated;
mod projections;

pub(super) struct Helper {
    package: Package,
    id: String,
    shared: BTreeMap<String, String>,
    inherited: BTreeMap<String, String>,
    children: BTreeMap<String, Rc<Helper>>,
    private: BTreeMap<String, PathBuf>,
    source: String,
    manifest: String,
    generated: Option<generated::Inputs>,
    projections: RefCell<BTreeMap<PathBuf, projections::Source>>,
    folder: Rc<tempfile::TempDir>,
    built: RefCell<BTreeMap<PathBuf, String>>,
}

impl Helper {
    // The checked helper can be a sibling in the application graph. Its
    // imports must all be the same regular crates used for the Rust check.
    // No private metadata, aliases or additional helper builds may cross.
    pub(super) fn matches(&self, alias: &str, selected: &Package) -> bool {
        let checked = &self.package;
        let imports = self.shared.iter().chain(&self.inherited);
        self.id == alias
            && checked.package_id == selected.package_id
            && checked.edition == selected.edition
            && checked.features == selected.features
            && checked.cargo_env == selected.cargo_env
            && checked.src == selected.src
            && self.generated.as_ref().map_or_else(|| selected.script.is_none(), |inputs| inputs.matches(selected))
            && ["debug_assertions", "overflow_checks", "panic", "name", "opt_level"]
                .iter()
                .all(|k| checked.profile[*k] == selected.profile[*k])
            && self.private.is_empty()
            && self.children.is_empty()
            && imports.clone().all(|(alias, key)| alias == key)
            && imports.map(|(_, key)| key.clone()).collect::<BTreeSet<_>>()
                == selected.deps.iter().map(|s| ident(s)).collect::<BTreeSet<_>>()
    }

    pub fn search_root(&self) -> &Path {
        self.folder.path()
    }

    pub fn verify(&self) -> Result<()> {
        ensure!(self.source == emit::hash(&self.package.src)?, "changed source for shared test helper {}", self.id);
        ensure!(
            self.manifest == digest(&self.package.src.parent().unwrap().join("Cargo.toml"))?,
            "changed shared helper manifest"
        );
        if let Some(inputs) = &self.generated {
            ensure!(inputs.matches(&self.package), "changed shared helper build inputs for {}", self.id);
        }
        for source in self.projections.borrow().values() {
            source.verify()?;
        }
        for child in self.children.values() {
            child.verify()?;
        }
        for (path, stamp) in self.built.borrow().iter() {
            ensure!(!path.is_symlink() && digest(path)? == *stamp, "changed helper metadata for {}", self.id);
        }
        Ok(())
    }

    pub fn evidence(&self) -> Result<Value> {
        let private =
            self.private.iter().map(|(name, path)| Ok((name, digest(path)?))).collect::<Result<BTreeMap<_, _>>>()?;
        let nested =
            self.children.iter().map(|(alias, h)| Ok((alias, h.evidence()?))).collect::<Result<BTreeMap<_, _>>>()?;
        let mut evidence = json!({"regular":self.shared,"inherited":self.inherited,"other_metadata":private,"source_sha256":self.source,
        "manifest_sha256":self.manifest,"package_id":self.package.package_id,"features":self.package.features,"nested":nested});
        if let Some(inputs) = &self.generated {
            evidence["generated"] = inputs.evidence();
        }
        Ok(evidence)
    }

    pub fn metadata(&self, client: &Command, dirs: &BTreeSet<PathBuf>) -> Result<PathBuf> {
        let sources = self.projections.borrow();
        let mut source = None;
        let mut args = client.get_args();
        while let Some(arg) = args.next() {
            if arg == "-L"
                && let Some(path) = args.next().and_then(|s| s.to_str()?.strip_prefix("dependency="))
                && let Some(projection) = sources.get(Path::new(path))
            {
                ensure!(source.is_none(), "ambiguous projection for test dependency {}", self.id);
                projection.verify()?;
                source = Some(projection);
            }
        }
        let (src, stamp) = source.map_or((&self.package.src, &self.source), |s| (&s.package.src, &s.hash));
        let mut cmd = Command::new("rustc");
        let key = self.command(client, dirs, &mut cmd)?;
        let key = digest_bytes(&serde_json::to_vec(&(key, stamp))?);
        let dest = self.folder.path().join(format!("lib{}-{key}.rmeta", self.id));
        if self.built.borrow().contains_key(&dest) {
            return Ok(dest);
        }
        let out = cmd.arg(src.join("lib.rs")).arg("--emit=metadata").arg("-o").arg(&dest).output()?;
        ensure!(
            out.status.success(),
            "recompiling shared helper {}: {}",
            self.id,
            String::from_utf8_lossy(&out.stderr)
        );
        self.built.borrow_mut().insert(dest.clone(), digest(&dest)?);
        self.verify()?;
        Ok(dest)
    }

    fn command(&self, client: &Command, dirs: &BTreeSet<PathBuf>, cmd: &mut Command) -> Result<String> {
        let mut externs = self.private.clone();
        let mut search = Vec::new();
        let mut args = client.get_args();
        while let Some(arg) = args.next() {
            if arg == "--extern" {
                let value = args.next().and_then(|s| s.to_str()).context("invalid test compiler dependency")?;
                if let Some((name, path)) = value.split_once('=') {
                    for (alias, shared) in &self.shared {
                        if shared == name {
                            ensure!(
                                externs.insert(alias.clone(), path.into()).is_none(),
                                "ambiguous shared crate {name}"
                            );
                        }
                    }
                }
            } else if arg == "-L" {
                search.push(args.next().context("missing dependency search path")?);
            }
        }
        for (alias, name) in &self.inherited {
            let lib = search
                .iter()
                .filter_map(|s| s.to_str()?.strip_prefix("dependency="))
                .map(|p| Path::new(p).join(format!("lib{name}.rmeta")))
                .find(|p| p.is_file())
                .with_context(|| format!("missing transitive metadata for {name}"))?;
            ensure!(externs.insert(alias.clone(), lib).is_none(), "ambiguous inherited metadata");
        }
        for (alias, child) in &self.children {
            let lib = child.metadata(client, dirs)?;
            ensure!(externs.insert(alias.clone(), lib).is_none(), "ambiguous nested helper metadata");
        }
        ensure!(
            externs.len() == self.private.len() + self.shared.len() + self.children.len() + self.inherited.len(),
            "missing shared metadata for {}",
            self.id
        );
        let keys = externs.iter().map(|(name, path)| Ok((name, digest(path)?))).collect::<Result<BTreeMap<_, _>>>()?;
        let key = digest_bytes(&serde_json::to_vec(&keys)?);
        configure_cargo(cmd, &self.package);
        cmd.env("RUSTC_BOOTSTRAP", "1").args([
            "--edition",
            &self.package.edition,
            "--target",
            TARGET,
            "--crate-name",
            &self.id,
            "--crate-type=lib",
            "--cap-lints=allow",
            "-Zalways-encode-mir=yes",
            "-Zmir-opt-level=0",
        ]);
        for (alias, file) in &externs {
            cmd.arg("--extern").arg(format!("{alias}={}", file.display()));
        }
        for path in search {
            cmd.arg("-L").arg(path);
        }
        for dir in dirs {
            cmd.arg("-L").arg(format!("dependency={}", dir.display()));
        }
        Ok(key)
    }
}

// A regular dependency can cross the boundary through several local test
// libraries. Rebuild the affected subgraph in topological order. Reuse a
// single instance at diamonds and keep unrelated Cargo artifacts private.
pub(super) struct Builder<'a> {
    p: &'a Package,
    graph: &'a Graph,
    regular: &'a BTreeSet<String>,
    meta: &'a Value,
    units: &'a [Value],
    artifacts: &'a [(Value, PathBuf)],
    scripts: &'a [Value],
    folder: Rc<tempfile::TempDir>,
    cache: BTreeMap<usize, Option<Rc<Helper>>>,
    visiting: BTreeSet<usize>,
}
impl<'a> Builder<'a> {
    pub fn new(
        p: &'a Package,
        graph: &'a Graph,
        regular: &'a BTreeSet<String>,
        meta: &'a Value,
        cargo: &'a Value,
        artifacts: &'a [(Value, PathBuf)],
        scripts: &'a [Value],
    ) -> Result<Self> {
        Ok(Self {
            p,
            graph,
            regular,
            meta,
            units: array(&cargo["units"])?,
            artifacts,
            scripts,
            folder: Rc::new(tempfile::tempdir()?),
            cache: Default::default(),
            visiting: Default::default(),
        })
    }
    pub fn prepare(&mut self, unit: &Value) -> Result<Option<Rc<Helper>>> {
        let index = self.units.iter().position(|u| std::ptr::eq(u, unit)).context("foreign dev unit")?;
        self.lookup(index)
    }
    fn lookup(&mut self, index: usize) -> Result<Option<Rc<Helper>>> {
        if let Some(cached) = self.cache.get(&index) {
            return Ok(cached.clone());
        }
        ensure!(self.visiting.insert(index), "cycle in test helper dependencies");
        let unit = self.units.get(index).context("invalid helper index")?;
        let helper = self.inspect(unit)?.map(Rc::new);
        self.visiting.remove(&index);
        self.cache.insert(index, helper.clone());
        Ok(helper)
    }
    fn inspect(&mut self, unit: &Value) -> Result<Option<Helper>> {
        if !text(&unit["pkg_id"])?.starts_with("path+")
            || unit["target"]["kind"] != json!(["lib"])
            || unit["platform"] != TARGET
            || unit["mode"] != "check"
        {
            return Ok(None);
        }
        let (p, graph, meta, units, artifacts) = (self.p, self.graph, self.meta, self.units, self.artifacts);
        let mut shared = BTreeMap::new();
        let mut inherited = BTreeMap::new();
        let mut children = BTreeMap::new();
        let mut others = vec![];
        let mut script = None;
        for edge in array(&unit["dependencies"])? {
            let ix = usize::try_from(edge["index"].as_u64().context("missing helper edge")?)?;
            let dep = units.get(ix).context("invalid helper edge")?;
            let alias = text(&edge["extern_crate_name"])?;
            if dep["mode"] == "run-custom-build" {
                ensure!(script.replace(dep).is_none(), "multiple shared helper build scripts");
            } else if let Some(normal) = self.regular.iter().find(|key| dep["pkg_id"] == graph[*key].package_id) {
                let selected = &graph[normal];
                let scope = if p.deps.contains(normal) { &mut shared } else { &mut inherited };
                ensure!(
                    dep["target"]["kind"] == json!(["lib"])
                        && dep["platform"] == TARGET
                        && dep["target"]["src_path"] == json!(origin(selected).join("lib.rs"))
                        && dep["features"] == json!(selected.features)
                        && dep["target"]["name"] == ident(normal)
                        && dep["mode"] == "check"
                        && scope.insert(alias.to_owned(), ident(normal)).is_none(),
                    "shared test dependency {normal} has different inputs"
                );
            } else if let Some(nested) = self.lookup(ix)? {
                ensure!(children.insert(alias.to_owned(), nested).is_none(), "duplicate helper alias {alias}");
            } else {
                others.push((alias, dep));
            }
        }
        if shared.is_empty() && inherited.is_empty() && children.is_empty() {
            return Ok(None);
        }
        let mut private = BTreeMap::new();
        for (name, dep) in others {
            ensure!(
                dep["platform"] == TARGET && dep["mode"] == "check" && dep["target"]["kind"] == json!(["lib"]),
                "shared helper requires another host or native input {name}"
            );
            let mut found = artifacts.iter().filter(|(a, path)| {
                a["package_id"] == dep["pkg_id"]
                    && a["features"] == dep["features"]
                    && a["target"]["src_path"] == dep["target"]["src_path"]
                    && path.extension().is_some_and(|v| v == "rmeta")
            });
            let (_, path) = found.next().with_context(|| format!("missing helper dependency {name}"))?;
            ensure!(
                found.next().is_none() && private.insert(name.to_owned(), path.clone()).is_none(),
                "ambiguous helper dependency {name}"
            );
        }
        let m =
            array(&meta["packages"])?.iter().find(|m| m["id"] == unit["pkg_id"]).context("missing workspace helper")?;
        let id = text(&unit["target"]["name"])?.to_owned();
        let manifest = Path::new(text(&m["manifest_path"])?).parent().context("invalid helper manifest")?;
        let src = manifest.join("src");
        ensure!(
            unit["target"]["src_path"] == json!(src.join("lib.rs"))
                && manifest.is_absolute()
                && fs::metadata(&src)?.is_dir(),
            "nonstandard workspace helper"
        );
        let source = emit::hash(&src)?;
        let mut package = Package {
            package_id: text(&unit["pkg_id"])?.to_owned(),
            edition: text(&unit["target"]["edition"])?.into(),
            features: serde_json::from_value(unit["features"].clone())?,
            profile: unit["profile"].clone(),
            cargo_env: BTreeMap::from([
                ("CARGO_PKG_NAME".into(), text(&m["name"])?.into()),
                ("CARGO_PKG_VERSION".into(), text(&m["version"])?.into()),
                ("CARGO_CRATE_NAME".into(), id.clone()),
                ("CARGO_MANIFEST_DIR".into(), manifest.to_str().context("non-UTF8 manifest")?.into()),
            ]),
            resource_root: Some(text(&meta["workspace_root"])?.into()),
            src,
            ..Default::default()
        };
        let generated = script.map(|run| generated::attach(self, &mut package, run)).transpose()?;
        let manifest = digest(&manifest.join("Cargo.toml"))?;
        Ok(Some(Helper {
            package,
            id,
            shared,
            inherited,
            children,
            private,
            source,
            manifest,
            generated,
            projections: RefCell::default(),
            folder: self.folder.clone(),
            built: RefCell::default(),
        }))
    }
}
