//! Make a disjoint shared callback capture explicit. The new borrow is
//! evaluated exactly where the original closure expression was evaluated.
use crate::{
    graph::Package,
    projection::Executable,
    resolve::{BodyRule, Resolver},
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

const BINDING: &str = "__bald_callback";

#[derive(Debug, Eq, PartialEq)]
struct Capture {
    end: usize,
    field: std::ops::Range<usize>,
    reference: String,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Capture>>;

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix("field_capture\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [lo, hi, receiver, last, base, field] = fields.as_slice() else {
            bail!("invalid callback capture evidence")
        };
        let (file, start) = at(src, lo)?;
        let position = |text: &str| -> Result<usize> {
            let (other, pos) = at(src, text)?;
            ensure!(other == file, "callback spans more than one file");
            Ok(pos)
        };
        let end = position(hi)?;
        let field_range = position(receiver)?..position(last)?;
        ensure!(
            start < field_range.start && !field_range.is_empty() && field_range.end < end,
            "callback field outside the closure"
        );
        let reference = format!("{base}.{field}");
        let capture = Capture { end, field: field_range, reference };
        ensure!(plan.entry(file).or_default().insert(start, capture).is_none(), "repeated callback capture");
    }
    Ok(plan)
}

fn rewrite(src: &Path, plan: &Plan) -> Result<Vec<Value>> {
    let mut changes = vec![];
    for (file, sites) in plan {
        let mut code = fs::read_to_string(file)?;
        let relative = file.strip_prefix(src)?;
        ensure!(!code.contains(BINDING), "reserved callback binding in {relative:?}");
        let mut next = code.len();
        for (&start, site) in sites.iter().rev() {
            let end = site.end;
            ensure!(end <= next, "nested or overlapping callback captures");
            let literal = code.get(start..end).context("invalid closure span")?;
            let syn::Expr::Closure(expr) = syn::parse_str(literal)? else { bail!("expected a direct closure") };
            ensure!(
                expr.capture.is_none()
                    && expr.attrs.is_empty()
                    && expr.asyncness.is_none()
                    && matches!(*expr.body, syn::Expr::Call(_)),
                "unexpected callback closure"
            );
            ensure!(code.get(site.field.clone()) == Some(&site.reference), "indirect or changed callback field");
            let mut closure = literal.to_owned();
            closure.replace_range(site.field.start - start..site.field.end - start, BINDING);
            let block = format!("{{ let {BINDING} = &*{}; {closure} }}", site.reference);
            code.replace_range(start..end, &block);
            changes.push(json!({"file":relative,"byte":start,"field":site.reference}));
            next = start;
        }
        syn::parse_file(&code)?;
        fs::write(file, code)?;
    }
    Ok(changes)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    let initial = plan(src, rows)?;
    if initial.is_empty() {
        return Ok(None);
    }
    ensure!(matches!(p.edition.as_str(), "2021" | "2024"), "precise field captures need the 2021 edition");
    let second = plan(src, &r.discover_mode(id, p, src, !p.test)?)?;
    ensure!(initial == second, "callback captures differ under cfg(test)");
    let collect =
        || Executable::collect(|test, remap| r.executable_fingerprints(id, p, src, test, remap, BodyRule::Closure));
    let before = collect()?;
    let changes = rewrite(src, &initial)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(plan(src, &r.discover_mode(id, p, src, test)?)?.is_empty(), "unresolved callback capture");
    }
    let report = json!({
        "rule":"disjoint callback captures","classification":"experimental","edits":changes,
        "verification":"Resolved Sync bound and immutable field capture. Compared optimized typed Rust MIR without inlining, lexical scopes or debug bindings in library and tests.",
        "limit":"Direct calls through a shared dyn Fn + Sync field. No change to the parent type's thread safety. Check Rattle clients separately."
    });
    Ok(Some(before.verify(&collect()?, src, p, "callback capture", report)?))
}
