//! Recheck users with metadata produced from the projected provider.
//! Use a separate metadata directory for all transitive users. The
//! ordinary resolver must keep seeing the original Cargo interface.
use super::*;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs};

const MANIFEST: &str = "borrowed-views.json";

pub(super) struct Projected {
    dir: std::sync::Arc<tempfile::TempDir>,
    receipts: BTreeMap<String, Value>,
}

impl Resolver<'_> {
    pub(crate) fn register_view(&self, name: &str, p: &Package, src: &Path, stage: &Path, digest: &str) -> Result<()> {
        let id = ident(name);
        ensure!(p.binaries.is_empty(), "a binary cannot provide a named view");
        let mut state = self.views.borrow_mut();
        if state.is_none() {
            *state = Some(Projected { dir: tempfile::tempdir()?.into(), receipts: BTreeMap::new() });
        }
        let projected = state.as_mut().unwrap();
        let peer = Self::in_directory(self.graph, self.sysroot.clone(), projected.dir.clone());
        let path = peer.dir.path().join(format!("lib{id}.rmeta"));
        let receipt = json!({"name":name,"provider":true,"witness_sha256":digest,"providers":[name]});
        if let Some(prior) = projected.receipts.get(name) {
            ensure!(prior == &receipt && path.is_file(), "different named view for the same provider");
        } else {
            ensure!(!path.try_exists()?, "a consumer was built before the named view");
            let mut cmd = Command::new("rustc");
            peer.configure(&mut cmd, &id, p, src)?;
            Self::dispatch_metadata(&mut cmd, &path)?;
            projected.receipts.insert(name.to_owned(), receipt.clone());
        }
        crate::save_json(&stage.join(MANIFEST), &receipt)
    }

    pub(crate) fn check_view_client(
        &self,
        root: &Path,
        stage: &Path,
        name: &str,
        p: &Package,
        labels: &BTreeMap<String, String>,
    ) -> Result<Option<Value>> {
        let mut state = self.views.borrow_mut();
        let mut providers = BTreeSet::new();
        for key in p.deps.union(&p.test_deps) {
            let label = labels.get(key).context("missing view dependency label")?;
            let receipt = state.as_ref().and_then(|s| s.receipts.get(key));
            if receipt.is_none() && !root.join(label.trim_start_matches("//")).join(MANIFEST).try_exists()? {
                continue;
            }
            let dir = crate::support::checked_package(root, label, &ident(key))?;
            let stored: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST))?)?;
            ensure!(
                Some(&stored) == receipt && p.deps.contains(key),
                "missing fresh metadata for projected dependency {key}"
            );
            let names: BTreeSet<String> = serde_json::from_value(stored["providers"].clone())?;
            providers.extend(names);
        }
        if providers.is_empty() {
            return Ok(None);
        }
        let projected = state.as_mut().context("missing projected metadata graph")?;
        let peer = Self::in_directory(self.graph, self.sysroot.clone(), projected.dir.clone());
        let id = ident(name);
        let mut results = Vec::new();
        for test in [false, true] {
            let old = self.qualified_mir(&id, p, &p.src, test)?;
            let mut cmd = peer.qualified_command(&p.src, "diagnostics")?;
            cmd.arg("--cap-lints=allow");
            peer.configure_supplier(&mut cmd, &id, p, &p.src, None)?;
            if test {
                ensure!(
                    self.tests.borrow().get(&p.src).is_none_or(|t| t.gate.is_none()),
                    "gated test graph cannot validate a named view"
                );
                self.with_tests(&mut cmd, p)?;
            }
            let current = checked(&mut cmd).with_context(|| format!("checking {name} against named views"))?;
            ensure!(old == current, "projected slice interface changes the qualified MIR of {name} (test={test})");
            results.push(self.mir_digest(&id, p, &p.src, test, &old)?);
        }
        let receipt =
            json!({"name":name,"provider":false,"providers":providers,"library":results[0],"test":results[1]});
        if let Some(prior) = projected.receipts.insert(name.to_owned(), receipt.clone()) {
            ensure!(prior == receipt, "inconsistent borrowed view replay");
        }
        crate::save_json(&stage.join(MANIFEST), &receipt)?;
        Ok(Some(json!({"rule":"named slice client","classification":"evidence","replay":receipt,
            "verification":"Unchanged qualified Rust MIR with projected dependencies for normal and test builds."})))
    }
}
