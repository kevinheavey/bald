//! Monomorphize just the unsized parameter of a private function and
//! its borrowed enum. Keep every other type parameter generic. A Rust
//! control crate contains the original and all specializations together,
//! so rustc can check their bodies and the exact targets of the callers.
use crate::{graph::Package, projection::Executable, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use source::Plan;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

mod source;
#[cfg(test)]
mod tests;

// Derive the exact old and new inventories from the joint compilation.
// Only retained callers get a second hash, with the resolved callee
// substituted in a copy of that caller's MIR.
fn split(src: &Path, plan: &Plan, rows: &str) -> Result<(String, String, Value)> {
    let (header, rest) = rows.split_once("locations-complete\n").context("missing private specialization locations")?;
    if let Some(reason) = rest.lines().find_map(|s| s.strip_prefix("family_rejected\t")) {
        bail!("private specialization rejected because {reason}");
    }
    let body = rest
        .strip_suffix("mir-complete\n")
        .context("private specialization changed its layout or typed Rust operations")?;
    let mut old = format!("{header}locations-complete\n");
    let mut new = old.clone();
    let mut remove = BTreeSet::new();
    let mut add = BTreeSet::new();
    let mut calls = BTreeMap::new();
    let mut layouts = BTreeMap::new();
    let mut constructors = None;
    let mut bodies = BTreeMap::<_, BTreeMap<_, _>>::new();
    let mut records = BTreeMap::new();
    let mut redirects = BTreeMap::new();
    let root = src.join("lib.rs");
    for line in body.lines() {
        match line.split('\t').collect::<Vec<_>>().as_slice() {
            ["family_body", key, name, fp] if fp.parse::<u128>().is_ok() => {
                ensure!(bodies.entry(*key).or_default().insert(*name, *fp).is_none(), "duplicate specialized body");
            }
            ["family_layout", key, size, align, count] => {
                let n = count.parse::<usize>()?;
                ensure!(*constructors.get_or_insert(n) == n, "inconsistent specialized enum constructors");
                ensure!(
                    layouts.insert(*key, [size.parse::<u64>()?, align.parse::<u64>()?]).is_none(),
                    "duplicate specialized layout"
                );
            }
            ["family_remove", owner] => ensure!(remove.insert(*owner), "duplicate original definition"),
            ["family_add", owner] => ensure!(add.insert(*owner), "duplicate specialized definition"),
            ["family_route", site, key] => {
                let (file, pos) = at(src, site)?;
                ensure!(
                    file == root && calls.insert(pos, key.to_string()).is_none(),
                    "invalid private specialization route"
                );
            }
            ["mir", owner, "redirect", fp] => {
                ensure!(redirects.insert(*owner, *fp).is_none(), "duplicate specialized caller")
            }
            ["mir", owner, kind, fp] => {
                ensure!(records.insert((*owner, *kind), *fp).is_none(), "duplicate specialized MIR record")
            }
            _ => bail!("malformed private specialization evidence"),
        }
    }
    let keys = plan.calls.values().map(String::as_str).collect::<BTreeSet<_>>();
    ensure!(
        calls == plan.calls && !redirects.is_empty() && !keys.is_empty(),
        "incomplete private specialization routes"
    );
    ensure!(
        layouts.keys().eq(&keys) && bodies.keys().eq(&keys) && bodies.values().all(|m| m.len() >= 2),
        "missing private specialization evidence"
    );
    let constructors = constructors.context("missing specialized enum constructors")?;
    let owners = records.keys().map(|k| k.0).collect::<BTreeSet<_>>();
    ensure!(
        !remove.is_empty()
            && remove.is_subset(&owners)
            && add.is_subset(&owners)
            && add.is_disjoint(&remove)
            && add.len() == remove.len() * keys.len()
            && bodies.values().all(|map| map.len().checked_add(constructors) == Some(remove.len())),
        "inconsistent private specialization inventory"
    );
    for ((owner, kind), fp) in records {
        let row = format!("mir\t{owner}\t{kind}\t{fp}\n");
        if !add.contains(owner) {
            old.push_str(&row);
        }
        if !remove.contains(owner) {
            if kind == "body"
                && !add.contains(owner)
                && let Some(value) = redirects.remove(owner)
            {
                new.push_str(&format!("mir\t{owner}\tbody\t{value}\n"));
            } else {
                new.push_str(&row);
            }
        }
    }
    ensure!(redirects.is_empty(), "unmatched specialized caller");
    old.push_str("mir-complete\n");
    new.push_str("mir-complete\n");
    Ok((
        old,
        new,
        json!({"size_alignment":layouts,"body_fingerprints":bodies,"removed":remove.len(),"added":add.len()}),
    ))
}

struct Control {
    old: Executable,
    new: Executable,
    report: Vec<Value>,
}

fn control(src: &Path, plan: &Plan, mut read: impl FnMut(bool, bool) -> Result<String>) -> Result<Control> {
    let mut next = BTreeMap::new();
    let mut report = vec![];
    let old = Executable::collect(|test, remap| {
        let raw = read(test, remap)?;
        let (old, new, result) = split(src, plan, &raw)?;
        if remap {
            report.push(result);
        }
        next.insert((test, remap), new);
        Ok(old)
    })?;
    let new = Executable::collect(|test, remap| {
        next.remove(&(test, remap)).context("missing private specialization control")
    })?;
    Ok(Control { old, new, report })
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    let root = src.join("lib.rs");
    let text = fs::read_to_string(&root)?;
    let Some(plan) = source::plan(src, &text, rows)? else {
        return Ok(None);
    };
    let alternate = r.discover_mode(id, p, src, !p.test)?;
    ensure!(
        source::plan(src, &text, &alternate)?.as_ref() == Some(&plan),
        "private specialization differs under cfg(test)"
    );
    let spec = format!("--bald-family={},{},{}", plan.fun, plan.data, plan.param);
    let collect = |level| {
        Executable::collect(|test, remap| r.body_fingerprints(id, p, src, test, remap, (level, "--bald-fingerprint")))
    };
    let original = [collect(0)?, collect(3)?];
    fs::write(&root, &plan.control)?;
    let joint = |level| control(src, &plan, |test, remap| r.body_fingerprints(id, p, src, test, remap, (level, &spec)));
    let controls = [joint(0)?, joint(3)?];
    fs::write(&root, &plan.output)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let mut comparisons = vec![];
    for ((level, old), joint) in [0, 3].into_iter().zip(original).zip(controls) {
        let new = collect(level)?;
        let a = old.verify(&joint.old, src, p, "original private specialization", json!({}))?;
        let b = joint.new.verify(&new, src, p, "translated private specialization", json!({}))?;
        comparisons.push(json!({"mir_opt_level":level,"original":a,"specialized":b,"implementations":joint.report}));
    }
    Ok(Some(json!({
        "rule":"specialize private borrowed enum","classification":"experimental",
        "function":plan.fun,"enum":plan.data,"parameter":plan.param,"sites":plan.calls,"comparisons":comparisons,
        "verification":"Compared enum layouts and instantiated Rust MIR operations, including nested closures. Checked every caller and retained body against a joint compilation in both library and test configurations.",
        "limit":"One private root function and a borrowed enum with a single consuming method. Only direct calls with a supported unsized argument. Rattle code generation needs independent runtime checks."
    })))
}
