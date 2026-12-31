//! Keep a real Rust child process behind a Rattle opaque handle. Only a
//! shared parameter with direct inherent id() calls is eligible here.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

pub const NAME: &str = "rt_process";
pub const MANIFEST: &str = "process-dependency.json";
pub const REFERENCE: &str = "pub use ::std::process::Child;\n";
const SOURCE: &str = include_str!("process_handle/lib.rt");
#[cfg(test)]
mod tests;

pub(super) fn candidate(records: &str) -> bool {
    records.lines().any(|s| s.starts_with("child_borrow\t"))
}

type Sites = BTreeMap<PathBuf, BTreeMap<usize, (usize, usize)>>;

fn inventory(src: &Path, facts: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in facts.lines().filter(|s| s.starts_with("child_")) {
        match row.split('\t').collect::<Vec<_>>().as_slice() {
            ["child_refuse", place] => bail!("unsupported child process borrow at {place}"),
            ["child_borrow", lo, hi, count] => {
                let (file, start) = at(src, lo)?;
                let (other, end) = at(src, hi)?;
                let calls = count.parse()?;
                ensure!(file == other && start < end && calls > 0, "invalid child process type span");
                ensure!(
                    sites.entry(file).or_default().insert(start, (end, calls)).is_none(),
                    "repeated child type span"
                );
            }
            _ => bail!("unrecognized child process use"),
        }
    }
    ensure!(!sites.is_empty(), "missing child process evidence");
    Ok(sites)
}

fn rewrite(src: &Path, files: Sites) -> Result<Vec<Value>> {
    let mut edits = Vec::new();
    for (file, sites) in files {
        let mut code = fs::read_to_string(&file)?;
        for (start, (end, calls)) in sites {
            let new = match code.get(start..end) {
                Some("std::process::Child") => "::rt_process::Child",
                Some("::std::process::Child") => "::rt_process  ::Child",
                _ => bail!("expected a directly named std::process::Child parameter"),
            };
            ensure!(new.len() == end - start, "child type changed width");
            edits.push(json!({"path":file.strip_prefix(src)?, "byte":start, "calls":calls, "replacement":new}));
            code.replace_range(start..end, new);
        }
        syn::parse_file(&code)?;
        fs::write(&file, code)?;
    }
    Ok(edits)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "child process handle needs an extern prelude");
    let inspect = |test| inventory(src, &r.discover_mode(id, p, src, test)?);
    let sites = inspect(false)?;
    ensure!(sites == inspect(true)?, "child process borrows differ under cfg(test)");
    let edits = r.check_facade(id, p, src, (NAME, REFERENCE), || rewrite(src, sites))?;
    let label = crate::support::publish_rust_import(root, NAME, SOURCE)?;
    let change = json!({
        "rule":"borrowed child process ID","classification":"foreign","library":label,
        "fixed_width":true,"sites":edits,"rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),
        "source_sha256":digest_bytes(SOURCE.as_bytes()),
        "verification":"The Rust facade re-exports std::process::Child. Compared qualified MIR in the library and its tests.",
        "limit":"Shared references used only for inherent Child::id(). Rattle's Rust interop supplies an opaque handle to the original Rust type. The imported method needs foreign review.",
    });
    crate::save_json(&src.parent().context("missing library root")?.join(MANIFEST), &change)?;
    Ok((label, change))
}
