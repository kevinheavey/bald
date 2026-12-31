//! Rattle puts the Unix byte constructors on OsStr and OsString. Keep
//! the original trait import local to the expression so Rust still calls
//! that exact method and no name is introduced in the enclosing block.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

#[derive(Clone, PartialEq, Eq)]
struct Target {
    owner: String,
    method: String,
    receiver: String,
}

#[derive(Clone, PartialEq, Eq)]
struct Call {
    end: usize,
    callee_end: usize,
    target: Target,
}
type Sites = BTreeMap<PathBuf, BTreeMap<usize, Call>>;

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|r| r.starts_with("unix_string\ttrait\t") || r.starts_with("unix_string\tqualified\t"))
}

fn sites(src: &Path, rows: &str, after: bool) -> Result<Sites> {
    let mut count = BTreeMap::<_, usize>::new();
    for key in rows.lines().filter_map(|r| r.strip_prefix("unix_seen\t")) {
        *count.entry(key).or_default() += 1;
    }
    let mut sites = Sites::new();
    for row in rows.lines().filter(|r| r.starts_with("unix_string\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [_, kind, owner, first, end, callee, last, method, receiver] = fields.as_slice() else {
            bail!("invalid Unix constructor evidence")
        };
        if *kind == "type" && (!after || *first == "expanded") {
            continue;
        }
        ensure!(
            matches!(*kind, "trait" | "type" | "qualified")
                && (!after || *kind == "type")
                && matches!(*owner, "OsStr" | "OsString"),
            "unexpected Unix constructor selection"
        );
        let (file, start) = at(src, first)?;
        let (other, finish) = at(src, end)?;
        let (p, callee_end) = at(src, last)?;
        ensure!(
            file == other
                && file == p
                && first == callee
                && start < callee_end
                && callee_end < finish
                && count.get(callee) == Some(&1),
            "ambiguous, expanded or indirect Unix constructor"
        );
        let target = Target { owner: (*owner).into(), method: (*method).into(), receiver: (*receiver).into() };
        ensure!(
            sites.entry(file).or_default().insert(start, Call { end: finish, callee_end, target }).is_none(),
            "repeated Unix constructor site"
        );
    }
    Ok(sites)
}

#[derive(Default)]
struct Direct<'a>(BTreeMap<usize, &'a syn::ExprCall>);
impl<'ast> Visit<'ast> for Direct<'ast> {
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if call.args.len() == 1 && call.attrs.is_empty() && matches!(&*call.func, syn::Expr::Path(_)) {
            self.0.insert(call.span().byte_range().start, call);
        }
        syn::visit::visit_expr_call(self, call);
    }
}

fn replacement(text: &str, syntax: &syn::ExprCall, call: &Call) -> Result<(String, String)> {
    let syn::Expr::Path(expr) = syntax.func.as_ref() else { bail!("indirect Unix constructor") };
    let path = &expr.path;
    let owner = &call.target.owner;
    let method = if owner == "OsStr" { "from_bytes" } else { "from_vec" };
    let start = syntax.span().byte_range().start;
    ensure!(
        syntax.span().byte_range().end == call.end
            && expr.span().byte_range() == (start..call.callee_end)
            && expr.attrs.is_empty()
            && path.segments.len() > 1
            && path.segments.iter().all(|s| matches!(s.arguments, syn::PathArguments::None))
            && path.segments.last().is_some_and(|s| s.ident == method)
            && !text[start..call.callee_end].contains(['\n', '\r', '/']),
        "unsupported Unix constructor syntax"
    );
    let ty = if let Some(q) = &expr.qself {
        ensure!(
            q.as_token.is_some()
                && q.position + 1 == path.segments.len()
                && matches!(q.ty.as_ref(),syn::Type::Path(t) if t.qself.is_none()
                && t.path.segments.iter().all(|s|matches!(s.arguments,syn::PathArguments::None))),
            "unsupported qualified Unix constructor"
        );
        text[q.ty.span().byte_range()].to_owned()
    } else {
        format!("::std::ffi::{owner}")
    };
    let begin = path.span().byte_range().start;
    let end = path.segments[path.segments.len() - 2].ident.span().byte_range().end;
    let original = text.get(begin..end).context("missing Unix extension trait")?;
    Ok((format!("{{ use {original} as _; "), format!("{ty}::{method}")))
}

fn rewrite(src: &Path, planned: &Sites) -> Result<(Sites, Vec<Value>)> {
    let mut expected = Sites::new();
    let mut edits = vec![];
    for (file, calls) in planned {
        let text = fs::read_to_string(file)?;
        let tree = syn::parse_file(&text)?;
        let mut syntax = Direct::default();
        syntax.visit_file(&tree);
        let mut output = String::new();
        let mut cursor = 0;
        for (&start, call) in calls {
            let expr = syntax.0.get(&start).context("expected a direct Unix constructor")?;
            let (prefix, callee) = replacement(&text, expr, call)?;
            output.push_str(text.get(cursor..start).context("overlapping Unix constructors")?);
            output.push_str(&prefix);
            let new_start = output.len();
            output.push_str(&callee);
            let callee_end = output.len();
            output.push_str(&text[call.callee_end..call.end]);
            expected
                .entry(file.clone())
                .or_default()
                .insert(new_start, Call { end: output.len(), callee_end, target: call.target.clone() });
            output.push_str(" }");
            cursor = call.end;
            edits.push(json!({"file":file.strip_prefix(src)?,"byte":start,"before":&text[start..call.callee_end],"after":callee}));
        }
        output.push_str(&text[cursor..]);
        fs::write(file, output)?;
    }
    Ok((expected, edits))
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    ensure!(p.edition != "2015", "Unix constructor requires the extern prelude");
    let planned = sites(src, rows, false)?;
    ensure!(
        !planned.is_empty() && planned == sites(src, &r.discover_mode(id, p, src, !p.test)?, false)?,
        "Unix constructor selection differs under cfg(test)"
    );
    crate::script::check_staged_locations(src, id, p, r)?;
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (expected, edits) = rewrite(src, &planned)?;
    for (test, original) in [false, true].into_iter().zip(before) {
        let current = sites(src, &r.discover_mode(id, p, src, test)?, true)?;
        for (file, calls) in &expected {
            for (start, call) in calls {
                ensure!(
                    current.get(file).and_then(|s| s.get(start)) == Some(call),
                    "Unix constructor changed method or receiver"
                );
            }
        }
        ensure!(original == r.qualified_mir(id, p, src, test)?, "Unix constructor changed Rust MIR in test={test}");
    }
    Ok(json!({"rule":"Unix byte constructors","classification":"compatibility","sites":edits,
        "checked":["library","test"],"verification":"The receiver and standard extension method were resolved again after the edit. Qualified unoptimized MIR matched."}))
}
