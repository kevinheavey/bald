//! Supply the inferred type of the argument of a slice-index closure.
//! Never infer the index type from a method spelling or a literal.
use crate::{graph::Package, projection::Executable, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

const ANNOTATION: &str = ": usize";

#[derive(PartialEq, Eq)]
struct Site {
    start: usize,
    end: usize,
    callback: String,
    owner: String,
    inferred: bool,
}

type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn inspect(src: &Path, rows: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    let mut owners = BTreeSet::new();
    for row in rows.lines().filter_map(|r| r.strip_prefix("closure_index\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [form, closure, lo, hi, callback, owner] = fields.as_slice() else { bail!("invalid slice index record") };
        let (file, byte) = at(src, closure)?;
        let (a, start) = at(src, lo)?;
        let (b, end) = at(src, hi)?;
        let inferred = match *form {
            "inferred" => true,
            "usize" => false,
            "written" => continue,
            _ => bail!("invalid closure parameter form"),
        };
        ensure!(
            a == file
                && b == file
                && byte < start
                && start < end
                && matches!(*callback, "and_then" | "map" | "filter")
                && !owner.is_empty()
                && owners.insert(*owner),
            "invalid slice index closure"
        );
        let site = Site { start, end, callback: callback.to_string(), owner: owner.to_string(), inferred };
        ensure!(plan.entry(file).or_default().insert(byte, site).is_none(), "repeated slice index closure");
    }
    Ok(plan)
}

fn change(src: &Path, plan: &Plan) -> Result<(Plan, Vec<Value>)> {
    let mut sites = vec![];
    let mut after = Plan::new();
    for (file, calls) in plan {
        let source = fs::read_to_string(file)?;
        let mut rewritten = String::new();
        let mut last = 0;
        let mut shift = 0;
        for (&byte, call) in calls {
            let name = source.get(call.start..call.end).context("invalid index parameter span")?;
            syn::parse_str::<syn::Ident>(name)?;
            let expected = Site {
                start: call.start + shift,
                end: call.end + shift,
                callback: call.callback.clone(),
                owner: call.owner.clone(),
                inferred: false,
            };
            after.entry(file.clone()).or_default().insert(byte + shift, expected);
            if call.inferred {
                rewritten.push_str(source.get(last..call.end).context("overlapping slice index edits")?);
                rewritten.push_str(ANNOTATION);
                last = call.end;
                shift += ANNOTATION.len();
                sites.push(
                    json!({"file":file.strip_prefix(src)?,"byte":call.end,"binding":name,"callback":call.callback}),
                );
            }
        }
        if shift != 0 {
            rewritten.push_str(&source[last..]);
            syn::parse_file(&rewritten)?;
            fs::write(file, rewritten)?;
        }
    }
    ensure!(!sites.is_empty(), "missing slice index edits");
    Ok((after, sites))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let plan = inspect(src, rows)?;
    let read = |test| inspect(src, &r.discover_mode(id, p, src, test)?);
    ensure!(plan == read(!p.test)?, "slice index closures differ under cfg(test)");
    let collect = |level| {
        Executable::collect(|test, remap| r.body_fingerprints(id, p, src, test, remap, (level, "--bald-closure-index")))
    };
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let before = [collect(0)?, collect(3)?];
    let (after, sites) = change(src, &plan)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(read(test)? == after, "slice index closure resolution changed");
    }
    let mut levels = vec![];
    for (level, old) in [0, 3].into_iter().zip(before) {
        levels.push(old.verify(&collect(level)?, src, p, "slice index type", json!({"mir_opt_level":level}))?);
    }
    Ok(json!({
        "rule":"inferred slice index","classification":"experimental","sites":sites,"levels":levels,
        "verification":"Resolved the slice and Option methods and the unadjusted usize binding. Compared all typed Rust bodies in library and tests at MIR optimization levels 0 and 3.",
        "limit":"One bare closure argument passed to slice get, followed by an Option callback."
    }))
}
