//! A two-variant enum can store either of two borrows of the same
//! unsized type. Use the reference types as its two arguments. Only the
//! private generic producer needs a way to name the borrow at each
//! lifetime. The producer body and its higher-ranked callback stay generic.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

mod check;
mod source;
#[cfg(test)]
mod tests;

const TYPES: [&str; 2] = ["str", "[u8]"];
const PARAMS: [&str; 2] = ["__FirstView", "__SecondView"];
const TRAIT: &str = "__BaldView";

#[derive(Debug, Clone, PartialEq, Eq)]
struct Call {
    caller: String,
    kind: String,
    bytes: u64,
    align: u64,
    layout: String,
}
#[derive(Debug, Clone, PartialEq, Eq)]
struct Plan {
    file: PathBuf,
    data_at: usize,
    method_at: usize,
    data: String,
    receiver: String,
    method: String,
    calls: BTreeMap<usize, Call>,
}

struct Names {
    variants: [String; 2],
    payload: String,
    deref: String,
    parameter: String,
}

fn leaf(path: &str) -> &str {
    path.rsplit("::").next().unwrap()
}

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("enum_view\tplain\t"))
}
fn inventory(src: &Path, rows: &str, phase: &str) -> Result<Plan> {
    let mut result = None;
    for row in rows.lines().filter(|s| s.starts_with("enum_view\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [
            "enum_view",
            state,
            data_site,
            method_site,
            call_site,
            data,
            receiver,
            method,
            caller,
            kind,
            size,
            align,
            layout,
        ] = fields[..]
        else {
            bail!("invalid borrowed enum record")
        };
        if state != phase {
            continue;
        }
        let (file, data_at) = at(src, data_site)?;
        let (def, method_at) = at(src, method_site)?;
        let (use_file, pos) = at(src, call_site)?;
        let data = data.strip_prefix("::").context("nonlocal borrowed enum")?;
        let receiver = receiver.strip_prefix("::").context("nonlocal receiver")?;
        ensure!(
            file == def
                && file == use_file
                && TYPES.contains(&kind)
                && !layout.is_empty()
                && [data, receiver, method, caller].iter().all(|s| !s.is_empty()),
            "expected a single module and local producer"
        );
        let plan = result.get_or_insert_with(|| Plan {
            file: file.clone(),
            data_at,
            method_at,
            data: data.into(),
            receiver: receiver.into(),
            method: method.into(),
            calls: BTreeMap::new(),
        });
        ensure!(
            plan.file == file
                && plan.data_at == data_at
                && plan.method_at == method_at
                && plan.method == method
                && plan.data == data
                && plan.receiver == receiver,
            "multiple borrowed enum producers"
        );
        let site = Call {
            caller: caller.into(),
            kind: kind.into(),
            bytes: size.parse()?,
            align: align.parse()?,
            layout: layout.into(),
        };
        ensure!(plan.calls.insert(pos, site).is_none(), "duplicate borrowed enum call");
    }
    let map = result.context("no concrete calls to a borrowed enum producer")?;
    ensure!(TYPES.iter().all(|&t| map.calls.values().any(|c| c.kind == t)), "incomplete concrete borrow inventory");
    Ok(map)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let plan = inventory(src, rows, "plain")?;
    let other = r.discover_mode(id, p, src, !p.test)?;
    ensure!(plan == inventory(src, &other, "plain")?, "different borrowed enum calls in tests");
    let input = fs::read_to_string(&plan.file)?;
    let (text, expected, names) = source::edit(&input, &plan)?;
    let before = [r.staged_mir(id, p, src, false)?, r.staged_mir(id, p, src, true)?];
    let tracked = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    fs::write(&plan.file, text)?;
    let mut locations = vec![];
    let mut labels = vec![];
    for (test, mir) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        ensure!(
            !candidate(&rows) && expected == inventory(src, &rows, "lifted")?,
            "changed field, layout or call after lifting a borrowed enum"
        );
        labels.push(check::verify(&mir, &r.staged_mir(id, p, src, test)?, &plan, &names)?);
        locations.push(r.forward(id, p, src, test)?);
    }
    let observed = crate::script::check_forward_locations(&p.src, src, &tracked[0], Some(&tracked[1]), &locations)?;
    let calls = plan
        .calls
        .iter()
        .map(|(at, c)| {
            json!({"caller":c.caller,"at":at,"pointee":c.kind,
        "size":c.bytes,"alignment":c.align,"layout_sha256":digest_bytes(c.layout.as_bytes())})
        })
        .collect::<Vec<_>>();
    Ok(
        json!({"classification":"experimental","rule":"two borrowed enum variants","enum":plan.data,"file":plan.file.strip_prefix(src)?,
        "method":plan.method,"calls":calls,"tracked_references":observed,"renumbered_allocations":labels,
        "verification":"Compared Rust layouts, variance, variants, MIR and tracked calls for the library and tests.",
        "limit":"The private enum has different generic arguments. Code that observes its type name or identity needs separate review."}),
    )
}
