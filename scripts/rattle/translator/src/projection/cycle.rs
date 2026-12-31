//! Some associated type bounds require their own trait before the
//! compiler has finished defining it. Carry the other projection as
//! a type argument without changing any record's fields or methods.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

mod client;
mod edit;
mod evidence;
#[cfg(test)]
mod tests;

const PREFIX: &str = "__RtAssociated";
pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("assoc_cycle\tfamily\tcycle\t") || s.starts_with("assoc_client\tcycle\t"))
}

pub(crate) fn apply(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<Value> {
    let rows = r.discover(id, p, src)?;
    let records = rows.as_str();
    let clients = client::parse(src, records, "cycle")?;
    let initial = evidence::parse(src, records, "cycle")?;
    let (other, scope) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("record cycles require both Rust configurations")?;
    ensure!(
        (!initial.is_empty() || !clients.is_empty())
            && initial == evidence::parse(src, &other, "cycle")?
            && clients == client::parse(src, &other, "cycle")?,
        "record cycle differs under cfg(test)"
    );
    let imports = |after| {
        crate::import_cleanup::Inventory::capture_with(client::files(&clients), |test| {
            r.record_imports(id, p, src, test, after)
        })
    };
    let old_imports = imports(false)?;
    let before = [r.location_inputs(id, p, src, false)?, r.location_inputs(id, p, src, true)?];
    let mut all = vec![];
    crate::specialize::files(src, &mut all)?;
    for file in all {
        ensure!(!fs::read_to_string(file)?.contains(PREFIX), "record cycle helper collision");
    }
    let mut reports = Vec::new();
    for family in initial.values() {
        let old = fs::read_to_string(&family.file)?;
        let (new, mut report) = edit::rewrite(&old, family)?;
        report["file"] = json!(family.file.strip_prefix(src)?);
        fs::write(&family.file, new)?;
        reports.push(report);
    }
    let consumers = client::apply(src, &clients)?;
    let removed = old_imports.clean_against(src, imports(true)?)?;
    let dispatch = r.check_overlay(crate::resolve::Layer::Records, id, p, src, &scope)?;
    if let Some(previous) = forwarded {
        previous.recheck(p, src, &dispatch)?;
    }
    // Subsequent checks must load the exact provider used above. On
    // replay, regenerate these layers and compare the package digest.
    crate::save_json(
        &src.parent().context("missing record stage")?.join("records.json"),
        &json!({"families":reports,"consumers":consumers,"removed_imports":removed}),
    )?;
    let mut after = vec![];
    for test in [false, true] {
        let rows = r.discover_mode(id, p, src, test)?;
        client::verify(&clients, &client::parse(src, &rows, "lifted")?)?;
        let current = evidence::parse(src, &rows, "lifted")?;
        ensure!(current.len() == initial.len(), "incomplete record cycle verification");
        for (key, f) in &initial {
            f.check(current.get(key).context("missing record cycle after translation")?)?;
        }
        after.push(r.location_inputs(id, p, src, test)?);
    }
    let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &before, &after)?;
    Ok(json!({"rule":"recursive associated type bounds","classification":"experimental",
        "families":reports,"consumers":consumers,"removed_imports":removed,"tracked_references":tracked,"unread_sources":unread,
        "verification":"Checked both rustc configurations, the original and translated projection paths, the blanket implementation, all local storage impls and tracked source locations.",
        "limit":"Closed application. Record names in type_name and symbol names can change. Generated public aliases preserve the original parameter lists. The compiler needs an explicit record argument inside implementations of the recursive trait. Recheck all consumers and layouts."}))
}

// Standalone comparison drivers can themselves implement the external
// storage trait. Resolve their impls on both sides of the record change
// just like library consumers. These drivers have only one configuration.
pub(crate) fn driver(src: &Path, externs: &[String], search: &str, r: &Resolver<'_>) -> Result<Value> {
    let main = src.join("main.rs");
    let before = r.record_client(externs, search, &main, false)?;
    let sites = client::parse(src, &before, "cycle")?;
    let imports = |after| {
        let files = client::files(&sites);
        let hints = if files.is_empty() { vec![] } else { r.record_client_imports(externs, search, &main, after)? };
        crate::import_cleanup::Inventory::capture_with(files, |_| Ok(hints.clone()))
    };
    let original = imports(false)?;
    let changes = client::apply(src, &sites)?;
    let removed = original.clean_against(src, imports(true)?)?;
    if !changes.is_empty() {
        crate::script::check_locations(src)?;
    }
    let after = r.record_client(externs, search, &main, true)?;
    client::verify(&sites, &client::parse(src, &after, "lifted")?)?;
    Ok(json!({"consumers":changes,"removed_imports":removed,"sha256":crate::reports::digest(&main)?}))
}
