//! Preserve wrapping byte arithmetic on thin raw pointers. Only the
//! pointer casts and the name of the method change.
//! The receiver and the argument (including their evaluation order) stay
//! in place. rustc must infer the original destination type independently.
use crate::{
    graph::Package,
    projection::Executable,
    resolve::{BodyRule, Resolver},
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;

#[cfg(test)]
mod tests;

type Site = (PathBuf, usize);
type Calls = BTreeMap<Site, Step>;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Step {
    start: usize,
    end: usize,
    op: String,
    qualifier: String,
    pointer_type: String,
}

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|r| r.starts_with("byte_step\toriginal\t") || r.starts_with("byte_step_block\t"))
}

fn inventory(src: &Path, rows: &str, state: &str) -> Result<(Calls, BTreeSet<Site>)> {
    let mut calls = Calls::new();
    let mut other = BTreeSet::new();
    for row in rows.lines().filter(|r| r.starts_with("byte_step")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["byte_step_block", loc] => bail!("wrapping byte step needs a direct, sized raw pointer at {loc}"),
            ["byte_step_other", start] => {
                other.insert(at(src, start)?);
            }
            ["byte_step", kind, op @ ("add" | "sub" | "offset"), qual @ ("mut" | "const"), ty, lo, expr, hi] => {
                if *kind != state {
                    continue;
                }
                let (file, byte) = at(src, lo)?;
                let (begin, start) = at(src, expr)?;
                let (other, end) = at(src, hi)?;
                ensure!(
                    file == begin && file == other && start < byte && end > byte && !ty.is_empty(),
                    "invalid raw byte step"
                );
                let step = Step { start, end, op: (*op).into(), qualifier: (*qual).into(), pointer_type: (*ty).into() };
                ensure!(calls.insert((file, byte), step).is_none(), "raw byte step expanded more than once");
            }
            _ => bail!("unexpected byte step record"),
        }
    }
    Ok((calls, other))
}

fn rewrite(src: &Path, calls: &[Calls; 2]) -> Result<([Calls; 2], Vec<Value>)> {
    let mut grouped = BTreeMap::<&Path, BTreeMap<usize, &Step>>::new();
    for mode in calls {
        for ((path, byte), step) in mode {
            if let Some(prior) = grouped.entry(path).or_default().insert(*byte, step) {
                ensure!(step == prior, "byte step changes type or operation under cfg(test)");
            }
        }
    }
    let mut expected = [Calls::new(), Calls::new()];
    let mut report = vec![];
    for (path, sites) in grouped {
        let source = fs::read_to_string(path)?;
        let mut output = String::new();
        let mut from = 0;
        for (byte, step) in sites {
            let key = (path.to_owned(), byte);
            let prior = source.get(from..step.start).context("overlapping raw byte steps")?;
            let text = source.get(step.start..step.end).context("invalid raw pointer span")?;
            let mut expression = syn::parse_str::<syn::Expr>(text)?;
            while let syn::Expr::Paren(paren) = expression {
                expression = *paren.expr;
            }
            let syn::Expr::MethodCall(call) = expression else { bail!("ambiguous byte step receiver") };
            let method = call.method.span().byte_range();
            let receiver = call.receiver.span().byte_range();
            let finish = call.paren_token.span.close().byte_range().end;
            ensure!(
                call.attrs.is_empty()
                    && call.args.len() == 1
                    && call.turbofish.is_none()
                    && call.method == format!("wrapping_byte_{}", step.op)
                    && step.start + method.start == byte
                    && receiver.end < method.start
                    && method.end < finish,
                "unexpected byte method"
            );
            // An explicit .cast::<u8>() adds a rustc user type annotation.
            // Its index can shift the annotations of an enclosing struct
            // update and its inlined copies. The primitive pointer cast
            // preserves those indices, so the typed MIR check stays exact.
            output.push_str(prior);
            let start = output.len();
            output.push_str(&text[..receiver.start]);
            output.push('(');
            output.push_str(&text[receiver.clone()]);
            output.push_str(&format!(" as *{} u8)", step.qualifier));
            output.push_str(&text[receiver.end..method.start]);
            let offset = output.len();
            output.push_str(&format!("wrapping_{}", step.op));
            output.push_str(&text[method.end..finish]);
            output.push_str(".cast()");
            output.push_str(&text[finish..]);
            let after = Step { start, end: output.len(), ..step.clone() };
            for i in 0..2 {
                if calls[i].contains_key(&key) {
                    expected[i].insert((path.to_owned(), offset), after.clone());
                }
            }
            report.push(
                json!({"file":path.strip_prefix(src)?,"byte":step.start,"operation":step.op,"qualifier":step.qualifier,
                "library":calls[0].contains_key(&key),"test":calls[1].contains_key(&key),
                "before":text,"after":&output[start..]}),
            );
            from = step.end;
        }
        output.push_str(&source[from..]);
        fs::write(path, output)?;
    }
    ensure!(!report.is_empty(), "no direct wrapping byte steps");
    Ok((expected, report))
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let other = r.discover_mode(id, p, src, !p.test)?;
    let order = if p.test { [other.as_str(), rows] } else { [rows, other.as_str()] };
    let (library, nonlib) = inventory(src, order[0], "original")?;
    let (tests, nontest) = inventory(src, order[1], "original")?;
    ensure!(
        library.keys().chain(tests.keys()).all(|k| !nonlib.contains(k) && !nontest.contains(k)),
        "wrapping byte method also resolves to non-pointer code"
    );
    let collect =
        || Executable::collect(|test, remap| r.executable_fingerprints(id, p, src, test, remap, BodyRule::ByteSteps));
    let before = collect()?;
    let (expected, sites) = rewrite(src, &[library, tests])?;
    for (test, sites) in [false, true].into_iter().zip(expected) {
        r.check_lints(id, p, src, test)?;
        let now = r.discover_mode(id, p, src, test)?;
        let (changed, _) = inventory(src, &now, "chain")?;
        ensure!(
            !candidate(&now) && sites.iter().all(|(site, step)| changed.get(site) == Some(step)),
            "missing or mistyped raw byte step after translation, test={test}"
        );
    }
    let report = json!({"rule":"wrapping byte pointer steps","classification":"experimental","sites":sites,
        "verification":"rustc resolved core raw-pointer methods and the original thin pointer type at every site. Compared optimized typed operations with inlining after rustc removed storage markers, in both library and test builds.",
        "limit":"Sized pointees only. No conversion to an integer, bounds check, dereference or wider access. Check the translated clients separately."});
    before.verify(&collect()?, src, p, "raw pointer byte step", report)
}
