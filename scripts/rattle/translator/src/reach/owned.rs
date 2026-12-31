//! Specialize a closed owning pointer whose only live construction is a
//! slice. The provider, raw buffer and external call sites are one change.
//! Every file is compiled together by Cargo before Rattle generation.
use super::*;
use crate::graph::Package;
use crate::reports::digest_bytes;
use anchors::Edit;

mod syntax;
mod trace;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Site {
    Owner,
    Pointer,
    Slice(Range<usize>),
    Inferred,
    Other(Range<usize>),
}
struct Input {
    relative: PathBuf,
    path: PathBuf,
    source: String,
    sites: BTreeMap<usize, Site>,
    edits: Vec<Edit>,
}
impl Input {
    fn at(&self, r: Range<usize>) -> Result<&str> {
        self.source.get(r).context("invalid owning pointer range")
    }
    fn set(&mut self, range: Range<usize>, replacement: impl Into<String>) {
        self.edits.push(Edit { range, replacement: replacement.into(), prefix: 0 })
    }
    fn finish(mut self, staged: &Path) -> Result<anchors::Change> {
        self.edits.sort_by_key(|e| (e.range.start, e.range.end));
        let mut result = String::new();
        let mut after = 0;
        let mut edits = vec![];
        for edit in &self.edits {
            result.push_str(self.at(after..edit.range.start)?);
            let original = self.at(edit.range.clone())?;
            ensure!(
                original.matches('\n').count() == edit.replacement.matches('\n').count(),
                "owning pointer edit moved source lines"
            );
            edits.push(json!({"at":edit.range.start,"before":original,"after":edit.replacement}));
            result.push_str(&edit.replacement);
            after = edit.range.end;
        }
        result.push_str(&self.source[after..]);
        syn::parse_file(&result)?;
        let file = staged.join(&self.relative);
        ensure!(fs::read_to_string(&file)? == self.source, "changed owner input");
        fs::write(&file, &result)?;
        let report = json!({"file":self.relative,"edits":edits,
            "input_sha256":digest_bytes(self.source.as_bytes()),"output_sha256":digest_bytes(result.as_bytes())});
        Ok(anchors::Change { file, report, path: self.path, edits: self.edits })
    }
}

#[derive(Default)]
struct Unit {
    inputs: BTreeMap<PathBuf, Input>,
}
impl Unit {
    fn input(&mut self, p: &Package, file: &Path) -> Result<&mut Input> {
        let root = p.cargo_source.as_ref().unwrap_or(&p.src);
        let relative = file.strip_prefix(root)?.to_owned();
        ensure!(
            file.canonicalize()? == file && file.is_file() && p.src.join(&relative).canonicalize()?.starts_with(&p.src),
            "indirect storage input {}",
            file.display()
        );
        if !self.inputs.contains_key(file) {
            let source = fs::read_to_string(p.src.join(&relative))?;
            ensure!(!source.starts_with('\u{feff}'), "byte order mark in owner input");
            self.inputs.insert(
                file.into(),
                Input { relative, path: file.into(), source, sites: BTreeMap::new(), edits: vec![] },
            );
        }
        Ok(self.inputs.get_mut(file).unwrap())
    }
}
#[derive(Debug)]
struct Family {
    package: String,
    owner: PathBuf,
    owner_at: usize,
    pointer: PathBuf,
    pointer_at: usize,
    pointer_name: String,
}
fn site(s: &str) -> Result<(&Path, usize)> {
    let (p, b) = location(s).context("missing owner source position")?;
    Ok((Path::new(p), b))
}
fn inputs(dir: &Path, graph: &Graph, key: &str) -> Result<(Family, BTreeMap<String, Unit>)> {
    let names = graph.keys().map(|name| (ident(name), name)).collect::<BTreeMap<_, _>>();
    let mut units = BTreeMap::<String, Unit>::new();
    let mut family = None;
    for trace in records(dir)? {
        let unit = trace.file_stem().and_then(|s| s.to_str()).context("missing storage unit")?;
        for line in fs::read_to_string(dir.join(trace.with_extension("storage")))?.lines() {
            let row = line.split('\t').collect::<Vec<_>>();
            let [hash, kind, pos, lo, hi] = row.as_slice() else { bail!("invalid ownership record") };
            if *hash != key {
                continue;
            }
            let name = *names.get(unit).context("uncaptured storage client")?;
            let group = units.entry(name.clone()).or_default();
            let (file, at) = site(pos)?;
            let usage = match *kind {
                "owner" => {
                    let (pointer, pointer_at) = site(lo)?;
                    ensure!(family.is_none() && pointer != file, "ambiguous ownership declaration");
                    family = Some(Family {
                        package: name.clone(),
                        owner: file.into(),
                        owner_at: at,
                        pointer: pointer.into(),
                        pointer_at,
                        pointer_name: hi.to_string(),
                    });
                    group.input(&graph[name], pointer)?;
                    Site::Owner
                }
                "pointer" if *lo == "-" && *hi == "-" => Site::Pointer,
                "slice" | "other" => {
                    let (a, start) = site(lo)?;
                    let (b, end) = site(hi)?;
                    ensure!(a == file && b == file && at < start && start < end, "expanded ownership argument");
                    if *kind == "slice" { Site::Slice(start..end) } else { Site::Other(start..end) }
                }
                "inferred" => Site::Inferred,
                _ => bail!("expanded or unresolved owning pointer at {pos}"),
            };
            ensure!(
                group.input(&graph[name], file)?.sites.insert(at, usage).is_none(),
                "duplicate ownership use at {pos}"
            );
        }
    }
    Ok((family.context("missing projected owner")?, units))
}

pub(super) struct Change {
    pub files: Vec<anchors::Change>,
    pub report: Value,
    checks: trace::Checks,
}
impl Change {
    pub fn stage(&self, dir: &Path, src: &Path) -> Result<()> {
        for change in &self.files {
            ensure!(
                change.path.starts_with(src) && change.path.canonicalize()? == change.path,
                "ownership site outside package"
            );
            let dest = dir.join("overlay").join(change.path.strip_prefix("/")?);
            fs::create_dir_all(dest.parent().unwrap())?;
            fs::copy(&change.file, dest)?;
        }
        Ok(())
    }
    pub fn validate(&self, before: &Path, after: &Path, unit: &str) -> Result<()> {
        self.checks.validate(before, after, unit, &self.files)
    }
}

type Group = BTreeMap<String, (Package, Change)>;
fn propose(graph: &Graph, dir: &Path, key: &str, copies: &Path) -> Result<Group> {
    let (family, mut units) = inputs(dir, graph, key)?;
    ensure!(graph[&family.package].external, "expected an upstream owner");
    let mut roles = trace::Roles::default();
    let mut checks = BTreeMap::new();
    // Identify the provider roles first. The other units use only the
    // confirmed associated functions and never depend on their spelling.
    let provider = units.get_mut(&family.package).unwrap();
    let evidence = trace::bodies(dir, &ident(&family.package), provider)?;
    syntax::provider(provider, &family, &evidence, &mut roles)?;
    for (name, u) in &mut units {
        let evidence = if name == &family.package { &evidence } else { &trace::bodies(dir, &ident(name), u)? };
        let rules = syntax::project(u, &family, evidence, &roles)?;
        checks.insert(name.clone(), rules);
    }
    let mut changed = Group::new();
    for (name, u) in units {
        let staged = crate::resources::snapshot(&graph[&name], &copies.join(format!("owned-{}", ident(&name))))?;
        let mut files = vec![];
        for input in u.inputs.into_values() {
            files.push(input.finish(&staged.src)?);
        }
        crate::resources::verify(&staged)?;
        ensure!(!files.is_empty(), "empty owner projection");
        let rules = checks.remove(&name).unwrap();
        let report = json!({"rule":"allocator-backed slice ownership","provider":family.package,
            "source":files[0].report["file"],"files":files.iter().map(|f|&f.report).collect::<Vec<_>>(),
            "roles":rules.describe(),"owner":key,
            "limit":"Captured slice calls only. Requires Rust and Rattle checks of allocation, handoff, drop and layout. No general unsized ownership or external ABI."});
        changed.insert(name, (staged, Change { files, report, checks: rules }));
    }
    Ok(changed)
}

pub(super) fn prepare(
    dir: &Path,
    graph: &mut Graph,
    copies: &Path,
    report: &mut Value,
) -> Result<BTreeMap<String, Change>> {
    let mut changes = BTreeMap::new();
    if !dir.join("storage-ids").is_file() {
        return Ok(changes);
    }
    let ids = fs::read_to_string(dir.join("storage-ids"))?;
    for key in ids.lines() {
        match propose(graph, dir, key, copies) {
            Ok(group) => {
                for (name, (pkg, change)) in group {
                    ensure!(changes.insert(name.clone(), change).is_none(), "overlapping owning pointer projections");
                    graph.insert(name, pkg);
                }
            }
            Err(e) => report["storage_refusals"][key] = json!(format!("{e:#}").chars().take(1800).collect::<String>()),
        }
    }
    Ok(changes)
}
