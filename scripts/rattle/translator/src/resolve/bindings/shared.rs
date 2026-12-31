//! Rebuild a dependency graph with one, and only one, version of the
//! declaration provider. These are disposable metadata-only compilations.
use super::*;

impl Resolver<'_> {
    pub(crate) fn seed_bindings(&self, provider: &str, lib: &Path) -> Result<()> {
        ensure!(self.replay.is_some(), "cannot replace an original binding");
        let file = self.dir.path().join(format!("lib{}.rmeta", ident(provider)));
        ensure!(!file.try_exists()?, "provider already compiled in the replay");
        std::fs::copy(lib, &file)?;
        Ok(())
    }

    // A specialization may change a C callee, a promoted argument, or
    // a reborrow. Rebuild callers with the checked source, never by
    // redirecting an already-compiled crate to a different provider.
    pub(crate) fn project_dependency(&self, name: &str, p: &Package, src: &Path) -> Result<()> {
        ensure!(self.replay.is_some(), "cannot replace a dependency of the original graph");
        let id = ident(name);
        let out = self.dir.path().join(format!("lib{id}.rmeta"));
        ensure!(!out.try_exists()?, "{name} was used before its binding check");
        let mut cmd = Command::new("rustc");
        self.configure(&mut cmd, &id, p, src)?;
        Self::dispatch_metadata(&mut cmd, &out)
    }
}

// The published C model can also change packed field types. Keep the
// other, unrelated metadata layers and the compiler's checked helper
// crates, but rebuild every path back to the binding from source.
impl Resolver<'_> {
    pub(crate) fn staged_binding_graph<'a>(&'a self, root: &str, provider: &str, lib: &Path) -> Result<Resolver<'a>> {
        let next = Resolver::for_binding_replay(self.graph, self)?;
        let selected = crate::graph::closure(self.graph, &[root.to_owned()])?;
        let mut keep = selected.iter().map(|s| format!("lib{}.rmeta", ident(s))).collect::<BTreeSet<_>>();
        ensure!(keep.len() == selected.len(), "ambiguous crate name on a shared binding path");
        keep.insert(format!("lib{}.rmeta", crate::forward::NAME));
        let original = self.dir.path();
        for from in self.layers(&original.join("byte_strings")) {
            if !from.try_exists()? {
                continue;
            }
            let to = next.dir.path().join(from.strip_prefix(original)?);
            std::fs::create_dir_all(&to)?;
            for entry in std::fs::read_dir(&from)? {
                let entry = entry?;
                if entry.file_name().to_str().is_some_and(|name| keep.contains(name)) {
                    ensure!(entry.file_type()?.is_file(), "expected compiler metadata");
                    std::fs::hard_link(entry.path(), to.join(entry.file_name()))?;
                }
            }
        }
        next.publish_replay_metadata(provider, lib)?;
        Ok(next)
    }

    // Only directory entries in this private replay can change. The
    // original metadata and the other signature model stay immutable.
    fn publish_replay_metadata(&self, name: &str, lib: &Path) -> Result<()> {
        ensure!(self.replay.is_some(), "cannot publish into the reference graph");
        let base = self.dir.path();
        let key = format!("lib{}.rmeta", ident(name));
        for layer in self.layers(&base.join("byte_strings")) {
            let dest = layer.join(&key);
            if layer == base || dest.try_exists()? {
                let pending = layer.join("binding.pending");
                std::fs::hard_link(lib, &pending)?;
                std::fs::rename(pending, dest)?;
            }
        }
        Ok(())
    }

    pub(crate) fn recompile_binding_user(&self, name: &str, src: &Path) -> Result<()> {
        let p = &self.graph[name];
        let id = ident(name);
        let mut cmd = self.staged_command(&id, p, src, false, Command::new("rustc"))?;
        let scratch = tempfile::tempdir_in(self.dir.path())?;
        let out = scratch.path().join(format!("lib{id}.rmeta"));
        Self::dispatch_metadata(&mut cmd, &out)?;
        self.publish_replay_metadata(name, &out)
    }

    pub(crate) fn shared_dependency(&self, name: &str) -> Result<&Package> {
        self.graph.get(name).context("missing binding dependency")
    }
}

impl CallCheck<'_, '_> {
    pub(crate) fn compare_parent_graph(&self, projected: &Resolver<'_>) -> Result<Vec<String>> {
        let id = ident(self.name);
        let mut digests = vec![];
        for test in [false, true] {
            let compare = |scope: &str| -> Result<String> {
                let read = |r: &Resolver<'_>| r.staged_mir_with_scope(&id, self.package, self.source, test, scope);
                let before = read(self.resolver).context("reading the original staged caller")?;
                let after = read(projected).context("reading the staged caller with shared bindings")?;
                ensure!(!before.is_empty(), "empty caller MIR in staged binding replay");
                crate::mir_labels::compare(&before, &after)
                    .context("shared bindings changed the staged Rust caller")?;
                Ok(before)
            };
            let before = compare("diagnostics")?;
            digests.push(Resolver::digest_with_remap(test, &before, compare)?);
        }
        Ok(digests)
    }
}
