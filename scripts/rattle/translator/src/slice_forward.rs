//! Retain a shared or mutable slice borrow while avoiding an unsized method
//! parameter. Both the original and the alternative are existing public
//! methods of the same dependency, checked by the compiler adapter.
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

#[derive(Debug, PartialEq, Eq)]
struct Call {
    start: usize,
    argument: std::ops::Range<usize>,
    form: Form,
    from: String,
    to: String,
    route: String,
    terminal: String,
}
#[derive(Debug, PartialEq, Eq)]
enum Form {
    Shared,
    Field,
    Range,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Call>>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut result = Plan::new();
    for row in records.lines().filter_map(|s| s.strip_prefix("slice_forward\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [start, name, lo, hi, from, to, route, terminal, form] = fields.as_slice() else {
            bail!("invalid slice forwarding evidence")
        };
        let (file, method) = at(src, name)?;
        let position = |text: &str| -> Result<usize> {
            let (other, offset) = at(src, text)?;
            ensure!(other == file, "slice call crosses file boundary");
            Ok(offset)
        };
        let start = position(start)?;
        let argument = position(lo)?..position(hi)?;
        ensure!(
            start < method
                && method.checked_add(from.len()).is_some_and(|end| end < argument.start)
                && !argument.is_empty(),
            "invalid slice call spans"
        );
        syn::parse_str::<syn::Ident>(from)?;
        syn::parse_str::<syn::Ident>(to)?;
        ensure!(from != to && !terminal.is_empty() && !route.is_empty(), "incomplete slice forwarding route");
        let call = Call {
            start,
            argument,
            form: match *form {
                "shared" => Form::Shared,
                "field" => Form::Field,
                "range" => Form::Range,
                _ => bail!("unknown slice argument form"),
            },
            from: from.to_string(),
            to: to.to_string(),
            route: route.to_string(),
            terminal: terminal.to_string(),
        };
        ensure!(result.entry(file).or_default().insert(method, call).is_none(), "repeated slice call");
    }
    Ok(result)
}

const FORWARD: &str = "--bald-slice-forward";

fn rewrite(src: &Path, plan: &Plan) -> Result<(Vec<Value>, String)> {
    let mut changes = vec![];
    let mut added = vec![];
    for (file, calls) in plan {
        let text = fs::read_to_string(file)?;
        let mut out = String::new();
        let mut cursor = 0;
        for (&method, c) in calls {
            let name = method..method + c.from.len();
            ensure!(cursor <= c.start && text.get(name.clone()) == Some(&c.from), "changed or overlapping slice call");
            let argument = text.get(c.argument.clone()).context("invalid slice argument span")?;
            out.push_str(&text[cursor..method]);
            out.push_str(&c.to);
            out.push_str(&text[name.end..c.argument.start]);
            let borrow = match (&c.form, syn::parse_str::<syn::Expr>(argument)?) {
                (Form::Shared, syn::Expr::Path(p))
                    if p.attrs.is_empty() && p.qself.is_none() && p.path.get_ident().is_some() =>
                {
                    // Do not turn the original reborrow into a copy of the slice pointer.
                    "&*"
                }
                (Form::Field, syn::Expr::Field(field))
                    if field.attrs.is_empty() && matches!(*field.base, syn::Expr::Path(_)) =>
                {
                    // A by-value parameter would move an existing field.
                    // Keep the original reborrow at the same argument.
                    "&mut *"
                }
                (Form::Range, syn::Expr::Reference(r))
                    if r.attrs.is_empty()
                        && r.mutability.is_some()
                        && let syn::Expr::Index(place) = &*r.expr
                        && place.attrs.is_empty()
                        && matches!(*place.expr, syn::Expr::Path(_))
                        && matches!(*place.index, syn::Expr::Range(_)) =>
                {
                    ""
                }
                _ => bail!("slice argument disagrees with the checked expression"),
            };
            if !borrow.is_empty() {
                added.push((file, out.len()));
                out.push_str(borrow);
            }
            out.push_str(argument);
            cursor = c.argument.end;
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":method,"from":c.from,"to":c.to,"argument":match c.form{Form::Shared=>"reborrow shared binding", Form::Field=>"reborrow field", Form::Range=>"keep range borrow"},"route":c.route,"terminal":c.terminal}));
        }
        out.push_str(&text[cursor..]);
        syn::parse_file(&out)?;
        fs::write(file, out)?;
    }
    Ok((changes, crate::projection::inserted(FORWARD, added)?))
}

fn checked(src: &Path, records: &str, expected: &Plan) -> Result<String> {
    let mut wanted = BTreeSet::new();
    for (file, calls) in expected {
        for c in calls.values() {
            ensure!(wanted.insert((file.clone(), c.start, c.route.as_str())), "duplicate expected slice route");
        }
    }
    let mut result = String::new();
    for row in records.split_inclusive('\n') {
        if let Some(data) = row.strip_prefix("slice_route\t") {
            let (location, route) = data.trim_end_matches('\n').split_once('\t').context("invalid MIR slice route")?;
            let (file, pos) = at(src, location)?;
            ensure!(wanted.remove(&(file, pos, route)), "unexpected MIR slice route");
        } else {
            result.push_str(row);
        }
    }
    ensure!(wanted.is_empty(), "unconfirmed MIR slice route");
    Ok(result)
}

fn collect(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    expected: &Plan,
    level: u8,
    mode: &str,
) -> Result<Executable> {
    Executable::collect(|test, remap| {
        let rows = r.body_fingerprints(id, p, src, test, remap, (level, mode))?;
        checked(src, &rows, expected)
    })
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let initial = plan(src, records)?;
    let second = plan(src, &r.discover_mode(id, p, src, !p.test)?)?;
    ensure!(!initial.is_empty() && initial == second, "slice forwarding differs under cfg(test)");
    let before = collect(src, id, p, r, &initial, 3, FORWARD)?;
    let calls = || initial.values().flat_map(|sites| sites.values());
    let has_shared = calls().any(|c| matches!(c.form, Form::Shared));
    // Optimized MIR alone can hide a lost reborrow of a shared slice.
    let original = has_shared.then(|| collect(src, id, p, r, &initial, 0, FORWARD)).transpose()?;
    let (edits, mode) = rewrite(src, &initial)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(plan(src, &r.discover_mode(id, p, src, test)?)?.is_empty(), "unresolved slice call");
    }
    let after = collect(src, id, p, r, &Plan::new(), 3, &mode)?;
    let rule = if calls().all(|c| matches!(c.form, Form::Shared)) {
        "forward shared slice by reference"
    } else if has_shared {
        "forward shared and mutable slices by reference"
    } else {
        "forward mutable slice by reference"
    };
    let mut output=before.verify(&after,src,p,"slice forwarding",json!({
        "rule":rule,"classification":"experimental","edits":edits,
        "verification":"Checked the complete forwarding MIR and the identical terminal trait call. Compared typed caller MIR after substituting the resolved function item and its matching monomorphization obligation and reindexing lint roots across the exact added reborrows.",
        "limit":"One public by-value peer forwarding a shared slice binding, mutable slice field or mutable range. The original two forwarding bodies must contain just a reborrow, a call, return and optional unwind propagation."
    }))?;
    if let Some(original) = original {
        output["unoptimized"] = original.verify(
            &collect(src, id, p, r, &Plan::new(), 0, &mode)?,
            src,
            p,
            "shared slice reborrow",
            json!({}),
        )?;
    }
    Ok(output)
}
