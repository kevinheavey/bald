//! A provider may publish native Rattle modules after the last stage
//! accepted by rustc. Bind the resolved Result implementation to its
//! complete source file at that stage. It must stay byte-for-byte intact
//! in the final target. Replay the whole provider to check its imports,
//! native helpers and other modules before relying on this evidence.
use super::*;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

const FILE: &str = "command-results.json";

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Evidence {
    file: PathBuf,
    sha256: String,
}
#[derive(Default)]
pub(crate) struct Checked(BTreeMap<String, Evidence>);

fn methods(rows: &str) -> Result<BTreeSet<String>> {
    let mut all = BTreeSet::new();
    for line in rows.lines().filter_map(|s| s.strip_prefix("status_passthrough\t")) {
        ensure!(!line.is_empty() && all.insert(line.to_owned()), "ambiguous Result adapter");
    }
    Ok(all)
}

impl Checked {
    pub(crate) fn capture(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, initial: &str) -> Result<Self> {
        let mut checked = Self::default();
        let original = methods(initial)?;
        if original.is_empty() {
            return Ok(checked);
        }
        let rows = r.discover_mode(id, p, src, false)?;
        let current = methods(&rows)?;
        for item in rows.lines().filter_map(|s| s.strip_prefix("status_origin\t")) {
            let (name, site) = item.split_once('\t').context("invalid adapter origin")?;
            if !original.contains(name) || !current.contains(name) || site == "expanded" {
                continue;
            }
            let (file, _) = at(src, site)?;
            ensure!(!file.is_symlink(), "linked Result adapter");
            let evidence =
                Evidence { file: file.strip_prefix(src)?.to_owned(), sha256: crate::reports::digest(&file)? };
            ensure!(checked.0.insert(name.to_owned(), evidence).is_none(), "ambiguous Result implementation");
        }
        Ok(checked)
    }

    pub(crate) fn finish(self, src: &Path) -> Result<Option<Value>> {
        let mut unchanged = BTreeMap::new();
        for (name, v) in self.0 {
            let path = src.join(&v.file);
            ensure!(!path.is_symlink(), "linked Result adapter");
            // Publication can replace a Rust module with a native module.
            // Only a surviving, identical file can witness the method.
            if path.try_exists()? && crate::reports::digest(&path)? == v.sha256 {
                unchanged.insert(name, v);
            }
        }
        if unchanged.is_empty() {
            return Ok(None);
        }
        let path = src.parent().context("missing command adapter stage")?.join(FILE);
        ensure!(!path.try_exists()?, "duplicate Result adapter inventory");
        crate::save_json(&path, &json!(unchanged))?;
        Ok(Some(json!({"classification":"compatibility","rule":"checked Result adapters",
            "methods":unchanged,"limit":"The adapter preserves successful values. Only error conversion runs on failure."})))
    }
}

pub(super) fn validate(
    root: &Path,
    dep: &str,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
) -> Result<BTreeSet<String>> {
    let unit = ident(dep);
    let label = labels.get(dep).context("untranslated exit status adapter provider")?;
    let package = support::checked_package(root, label, &unit)?;
    let manifest = package.join(FILE);
    // Check for native modules independently of the inventory. Removing
    // the inventory and recomputing the package label cannot switch a
    // mixed provider to a weaker check. The pointer and callback passes
    // each publish a helper alongside lib.rs.
    let native = fs::read_dir(package.join("src"))?
        .collect::<std::io::Result<Vec<_>>>()?
        .into_iter()
        .any(|entry| entry.path().extension().is_some_and(|extension| extension == "rt"));
    if native || manifest.try_exists()? {
        let provider = r.reference_graph().get(dep).context("missing Result adapter provider")?;
        let (rebuilt, changes) = crate::emit::generate(root, dep, provider, labels, r)
            .with_context(|| format!("replaying mixed Result provider {dep}"))?;
        ensure!(rebuilt == *label, "Result adapter replay changed {dep}");
        if manifest.try_exists()? {
            // The original Rust source under rust-reference predates
            // publication and cannot alone witness a native rewrite.
            ensure!(!manifest.is_symlink(), "linked Result adapter evidence");
            let rows: BTreeMap<String, Evidence> = serde_json::from_slice(&fs::read(&manifest)?)?;
            let evidence: Vec<_> = changes.iter().filter(|item| item["rule"] == "checked Result adapters").collect();
            ensure!(evidence.len() == 1 && evidence[0]["methods"] == json!(rows), "Result adapter inventory changed");
            let original = methods(&r.discover_mode(&unit, provider, &provider.src, false)?)?;
            return Ok(rows.into_keys().filter(|name| original.contains(name)).collect());
        }
    }
    let [before, after] = r.command_adapters(dep, &package.join("src"))?;
    Ok(&methods(&before)? & &methods(&after)?)
}
