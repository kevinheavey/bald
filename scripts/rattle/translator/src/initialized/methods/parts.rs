//! Restrict VecParts to direct by-value calls on the global Vec.
use super::{Extension, Package, Resolver, at, modules};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::path::Path;

pub const NAME: &str = "rt_vec_parts";
pub const MANIFEST: &str = "vec-parts.json";
pub const SOURCE: &str = include_str!("../parts.rs");
pub(super) const IMPORT: &str = "#[expect(unused_imports)] use ::rt_vec_parts::VecParts as _; ";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("vec_parts\t"))
}

fn read(src: &Path, rows: &str) -> Result<modules::Sites<String>> {
    let mut sites = modules::Sites::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix("vec_parts\t")) {
        let (kind, loc) = row.split_once('\t').context("invalid vector parts evidence")?;
        ensure!(kind == "move", "unsupported Vec::into_raw_parts receiver or expansion at {loc}");
        let (path, byte) = at(src, loc)?;
        ensure!(
            sites.entry(path).or_default().insert(byte, "into_raw_parts".into()).is_none(),
            "ambiguous vector parts call"
        );
    }
    ensure!(!sites.is_empty(), "missing vector parts evidence");
    Ok(sites)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    Extension {
        name: NAME, source: SOURCE, import: IMPORT, manifest: MANIFEST, read,
        rule: "global vector raw parts",
        verification: "rustc resolved an inherent method taking Vec<T, Global> by value. The import leaves qualified Rust MIR unchanged in the library and tests.",
        limit: "Ownership of the allocation and all live elements passes to the caller. The extension neither initializes spare capacity nor authorizes retyping the elements."
    }.install(root,src,id,p,r)
}
