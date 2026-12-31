//! Remove a raw slice type from a private Rust calling convention. Carry
//! the pointer and metadata separately, with the original shared borrow
//! limited to the old dereference. No new borrow can span the body.
mod syntax;
#[cfg(test)]
mod tests;

use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::visit::Visit;

const HELPERS: &str = r#"
type __RawSlice<T> = (*const T, usize);

#[inline(always)]
fn __take_slice<T>(data: &[T]) -> __RawSlice<T> {
    (data.as_ptr(), data.len())
}

#[inline(always)]
unsafe fn __read_len<T>(parts: (*const T, usize)) -> usize {
    // The original implicit reference required a valid shared slice here.
    unsafe { ::core::slice::from_raw_parts(parts.0, parts.1) }.len()
}
"#;

type Site = (PathBuf, usize);
type Plan = BTreeMap<Site, Event>;

#[derive(Clone, PartialEq, Eq, Debug)]
struct Event {
    end: usize,
    parameter: Site,
    index: usize,
    op: String,
    element: String,
    owner: String,
}

fn scan(src: &Path, records: &str, after: bool) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in records.lines().filter_map(|s| s.strip_prefix("slice_parameter\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [param, index, stage, op, lo, hi, elem, owner] = fields.as_slice() else {
            bail!("malformed raw slice parameter evidence");
        };
        ensure!(stage.parse::<bool>()? == after, "unresolved raw slice parameter");
        ensure!(matches!(*op, "decl" | "call" | "len" | "data"), "raw slice parameter or function escapes at {param}");
        let start = at(src, lo)?;
        let (file, end) = at(src, hi)?;
        ensure!(start.0 == file && start.1 < end, "invalid raw slice operation");
        let record = Event {
            end,
            parameter: at(src, param)?,
            index: index.parse()?,
            op: op.to_string(),
            element: elem.to_string(),
            owner: owner.to_string(),
        };
        ensure!(plan.insert(start, record).is_none(), "ambiguous raw slice parameter");
    }
    ensure!(!plan.is_empty(), "missing raw slice parameter evidence");
    for event in plan.values() {
        let decl = plan.get(&event.parameter).context("missing raw slice declaration")?;
        ensure!(
            decl.op == "decl" && event.owner == decl.owner && event.index == decl.index,
            "inconsistent slice parameter identity"
        );
    }
    Ok(plan)
}

fn edit(src: &Path, plans: &[Plan; 2]) -> Result<([Plan; 2], Vec<Value>)> {
    let mut files = Vec::new();
    crate::specialize::files(src, &mut files)?;
    for path in files {
        let text = fs::read_to_string(path)?;
        ensure!(
            ["__RawSlice", "__read_len", "__take_slice"].iter().all(|name| !text.contains(name)),
            "reserved raw slice helper name"
        );
    }
    let mut grouped = BTreeMap::<PathBuf, Vec<(usize, &Event)>>::new();
    for (site, event) in &plans[0] {
        let Some(other) = plans[1].get(site) else { bail!("raw slice parameter differs under cfg(test)") };
        // Test harnesses can change the crate hash. Check each original
        // definition hash against the edited source in its own mode.
        let mut control = other.clone();
        control.owner.clone_from(&event.owner);
        ensure!(&control == event, "raw slice operation differs under cfg(test)");
        grouped.entry(site.0.clone()).or_default().push((site.1, event));
    }
    ensure!(plans[0].len() == plans[1].len(), "extra raw slice use in test mode");
    let mut spans = BTreeMap::new();
    let mut changes = Vec::new();
    for (path, sites) in grouped {
        let text = fs::read_to_string(&path)?;
        let mut syntax = syntax::Syntax::default();
        syntax.visit_file(&syn::parse_file(&text)?);
        let mut result = String::new();
        let mut pos = 0;
        for (lo, e) in sites {
            result.push_str(text.get(pos..lo).context("overlapping raw slice edits")?);
            let edited = syntax.edit(&text, lo..e.end, &e.op)?;
            let at = result.len();
            result.push_str(&edited);
            spans.insert((path.clone(), lo), (at, result.len()));
            changes.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"operation":e.op,
                "element":e.element,"before":&text[lo..e.end],"after":edited}));
            pos = e.end;
        }
        result.push_str(&text[pos..]);
        fs::write(path, result)?;
    }
    let root = src.join("lib.rs");
    fs::write(&root, fs::read_to_string(&root)? + HELPERS)?;
    let expected = plans.each_ref().map(|p| {
        p.iter()
            .map(|(site, event)| {
                let (lo, hi) = spans[site];
                let mut row = event.clone();
                row.end = hi;
                row.parameter.1 = spans[&event.parameter].0;
                ((site.0.clone(), lo), row)
            })
            .collect()
    });
    Ok((expected, changes))
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let other = r.discover_mode(id, p, src, !p.test)?;
    let modes = if p.test { [other.as_str(), records] } else { [records, other.as_str()] };
    let plans = [scan(src, modes[0], false)?, scan(src, modes[1], false)?];
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, edits) = edit(src, &plans)?;
    let mut after = vec![];
    for (mode, plan) in expected.iter().enumerate() {
        let test = mode == 1;
        r.check_lints(id, p, src, test)?;
        let observed = scan(src, &r.discover_mode(id, p, src, test)?, true)?;
        ensure!(&observed == plan, "changed slice parameter, target, or resolved use");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before[0], Some(&before[1]), &after)?;
    Ok(json!({"rule":"private raw slice parameter","classification":"experimental",
        "tracked_references":tracked,"sites":edits,"helper_sha256":digest_bytes(HELPERS.as_bytes()),
        "limit":"Private unsafe Rust calls from shared slices only. The original caller must ensure validity at each length read. The data pointer remains raw."}))
}
