//! Rebuild private Cargo helpers that themselves use a projected API.
//! Inspect each library with its original imports, before enabling the
//! corresponding source for a single metadata directory.
use super::*;
use crate::resources;

pub(super) struct Source {
    pub(super) package: Package,
    pub(super) hash: String,
    _temp: tempfile::TempDir,
}

impl Source {
    pub(super) fn verify(&self) -> Result<()> {
        resources::verify(&self.package)?;
        ensure!(self.hash == emit::hash(&self.package.src)?, "changed projected test dependency");
        Ok(())
    }
}

impl Inputs {
    pub(crate) fn project_helpers(
        &self,
        stage: &Path,
        client: &Command,
        probe: impl Fn() -> Result<Command>,
        mut rewrite: impl FnMut(&Path, &BTreeMap<String, String>, Command) -> Result<Vec<Value>>,
    ) -> Result<BTreeMap<String, Value>> {
        let mut queue = self.helpers.values().collect::<Vec<_>>();
        let mut seen = BTreeMap::new();
        let mut report = BTreeMap::new();
        while let Some(h) = queue.pop() {
            if let Some(other) = seen.insert(&h.id, h) {
                ensure!(Rc::ptr_eq(h, other), "different test helpers named {}", h.id);
                continue;
            }
            queue.extend(h.children.values());
            h.verify()?;
            let temp = tempfile::tempdir_in(h.folder.path())?;
            let package = resources::snapshot(&h.package, &temp.path().join("src"))?;
            let src = &package.src;
            ensure!(h.source == emit::hash(src)?, "changed test helper snapshot");
            let mut cmd = probe()?;
            h.command(client, &self.dirs, &mut cmd)?;
            cmd.arg(src.join("lib.rs"));
            let imports = h.inherited.iter().chain(&h.shared).map(|(k, v)| (k.clone(), v.clone())).collect();
            let files = rewrite(src, &imports, cmd).with_context(|| format!("projecting test dependency {}", h.id))?;
            let hash = emit::hash(src)?;
            if files.is_empty() {
                ensure!(h.source == hash, "unrecorded test helper changes");
                continue;
            }
            ensure!(h.source != hash, "reported unchanged test helper {}", h.id);
            resources::verify(&package)?;
            crate::script::check_locations(src)?;
            report.insert(
                h.id.clone(),
                json!({"package_id":package.package_id,"original":h.source,"after":hash,"files":files}),
            );
            let mut sources = h.projections.borrow_mut();
            if let Some(existing) = sources.get(stage) {
                ensure!(existing.hash == hash, "conflicting test helper projections");
            } else {
                sources.insert(stage.to_owned(), Source { package, hash, _temp: temp });
            }
        }
        Ok(report)
    }
}
