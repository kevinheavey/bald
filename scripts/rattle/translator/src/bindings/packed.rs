//! Preserve the native packed ABI through pointers. The original Rust
//! projection is kept for replay. Lower its fields with the same pass
//! and the same registry used for every consuming Rust expression.
use super::*;

pub(super) struct Converted {
    pub(super) metadata: Metadata,
    source: String,
    registry: Value,
    paths: BTreeMap<String, String>,
}

pub(super) fn convert(
    provider: &str,
    p: &Package,
    r: &Resolver<'_>,
    dir: &Path,
    lib: &Metadata,
    items: &Entries,
) -> Result<Option<Converted>> {
    let id = ident(provider);
    let paths = declarations::packed_paths(&id, items);
    if paths.is_empty() {
        return Ok(None);
    }
    let lower = |original: &Path, stage: &str, view: View| -> Result<(String, Value, PathBuf)> {
        let src = dir.join(stage);
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        fs::copy(original.with_file_name("lib.rs"), &file)?;
        let (registry, dialect) = crate::packed::binding(&id, p, &src, r)?;
        let records = registry.as_object().context("missing packed records")?;
        ensure!(
            records.len() == paths.len() && paths.values().all(|k| records.contains_key(k)),
            "inconsistent packed definitions for {provider}"
        );
        let metadata = src.join(format!("lib{id}.rmeta"));
        r.binding_view(provider, &file, &metadata, view)?;
        Ok((dialect, registry, metadata))
    };
    let (mut source, registry, rust) = lower(&lib.rust, "packed", View::Rust)?;
    let fixed = if let Some(meta) = &lib.fixed {
        let (model, other, fixed) = lower(meta, "packed_fixed", View::Rattle)?;
        ensure!(registry == other, "fixed imports changed packed representations");
        source = model;
        Some(fixed)
    } else {
        None
    };
    Ok(Some(Converted { source, registry, paths, metadata: Metadata { rust, fixed } }))
}

impl Converted {
    pub(super) fn publish(&self, stage: &Path) -> Result<()> {
        let body = self.source.strip_prefix("#![no_std]\n").unwrap_or(&self.source);
        fs::write(stage.join("src/lib.rt"), format!("#![dialect(Rust)]\n{body}"))?;
        crate::save_json(&stage.join("packed.json"), &self.registry)
    }

    pub(super) fn describe(&self, stage: &Path, manifest: &mut Value) -> Result<BTreeSet<String>> {
        let consumers = manifest["consumers"].as_object().context("missing packed consumers")?;
        let mut users = BTreeSet::new();
        for (name, c) in consumers {
            let uses = c["uses"].as_array().context("missing requested declarations")?;
            if uses.iter().any(|key| key.as_str().is_some_and(|k| self.paths.contains_key(k))) {
                users.insert(name.clone());
            }
        }
        ensure!(!users.is_empty(), "unrequested packed binding");
        manifest["packed"] = json!({"sha256":crate::reports::digest(&stage.join("packed.json"))?,
            "records":self.paths,"consumers":users});
        Ok(users)
    }
}

pub(super) fn verify(dir: &Path, manifest: &Value, users: &BTreeSet<String>) -> Result<Option<Value>> {
    let registry = dir.join("packed.json");
    if users.is_empty() {
        ensure!(manifest.get("packed").is_none() && !registry.try_exists()?, "unexpected packed binding");
        return Ok(None);
    }
    let expected = &manifest["packed"];
    ensure!(
        expected["consumers"] == json!(users) && expected["sha256"] == crate::reports::digest(&registry)?,
        "packed binding evidence changed"
    );
    Ok(Some(serde_json::from_slice(&fs::read(registry)?)?))
}

pub(super) fn verify_consumer(registry: &Value, dir: &Path) -> Result<()> {
    let used: Value = serde_json::from_slice(&fs::read(dir.join("packed.json"))?)?;
    for (key, item) in registry.as_object().context("invalid packed registry")? {
        ensure!(used.get(key) == Some(item), "missing or changed packed binding {key}");
    }
    Ok(())
}
