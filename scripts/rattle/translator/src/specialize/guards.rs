//! Closed Boolean guards on private helpers. Retain the standard assert!
//! at the same source offset. Remove its inline const boundary only if
//! every possible instantiation at every call satisfies the guard.
//! A forwarded flag is quantified over both values, independently of the
//! other arguments. This does not depend on the linker's current options.
use super::{Package, Resolver, candidates, may_have_const_parameter};
use crate::expansion::tokens;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{BinOp, Expr, GenericArgument, ItemFn, Lit, PathArguments, Stmt, Type, UnOp, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

struct Guard {
    path: PathBuf,
    name: String,
    def: usize,
    keyword: usize,
    open: usize,
    close: usize,
    assertion: usize,
    operands: BTreeMap<usize, usize>,
    arity: usize,
    valid: BTreeSet<usize>,
    calls: BTreeMap<usize, Vec<Option<bool>>>,
}

fn condition(e: &Expr, params: &[&syn::Ident], bits: usize, refs: &mut BTreeMap<usize, usize>) -> Option<bool> {
    match e {
        Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() => {
            let name = p.path.get_ident()?;
            let pos = params.iter().position(|&id| id == name)?;
            refs.insert(name.span().byte_range().start, params[pos].span().byte_range().start);
            Some(bits & (1 << pos) != 0)
        }
        Expr::Lit(l) if l.attrs.is_empty() => match &l.lit {
            Lit::Bool(v) => Some(v.value),
            _ => None,
        },
        Expr::Paren(p) if p.attrs.is_empty() => condition(&p.expr, params, bits, refs),
        Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, UnOp::Not(_)) => {
            Some(!condition(&u.expr, params, bits, refs)?)
        }
        Expr::Binary(b) if b.attrs.is_empty() => {
            // Inspect both sides even where Rust would short-circuit.
            let left = condition(&b.left, params, bits, refs)?;
            let right = condition(&b.right, params, bits, refs)?;
            match b.op {
                BinOp::And(_) => Some(left && right),
                BinOp::Or(_) => Some(left || right),
                BinOp::Eq(_) => Some(left == right),
                BinOp::Ne(_) => Some(left != right),
                _ => None,
            }
        }
        _ => None,
    }
}

fn guard(path: &Path, f: &ItemFn) -> Option<Guard> {
    let g = &f.sig.generics;
    if !(1..=6).contains(&g.params.len())
        || g.where_clause.is_some()
        || f.sig.constness.is_some()
        || !f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
    {
        return None;
    }
    let params = g
        .const_params()
        .filter(|p| {
            p.attrs.is_empty()
                && p.default.is_none()
                && matches!(&p.ty, Type::Path(t) if t.qself.is_none() && t.path.is_ident("bool"))
        })
        .map(|p| &p.ident)
        .collect::<Vec<_>>();
    if params.len() != g.params.len() {
        return None;
    }
    let Stmt::Expr(Expr::Const(c), None) = f.block.stmts.first()? else { return None };
    let [Stmt::Expr(Expr::Macro(m), None)] = c.block.stmts.as_slice() else { return None };
    if !c.attrs.is_empty() || !m.attrs.is_empty() || !m.mac.path.is_ident("assert") {
        return None;
    }
    let expr = m.mac.parse_body::<Expr>().ok()?;
    let mut operands = BTreeMap::new();
    let mut valid = BTreeSet::new();
    for bits in 0..(1 << params.len()) {
        if condition(&expr, &params, bits, &mut operands)? {
            valid.insert(bits);
        }
    }
    if operands.is_empty() {
        return None;
    }
    Some(Guard {
        path: path.into(),
        name: f.sig.ident.to_string(),
        def: f.sig.ident.span().byte_range().start,
        keyword: c.const_token.span.byte_range().start,
        open: c.block.brace_token.span.open().byte_range().start,
        close: c.block.brace_token.span.close().byte_range().start,
        assertion: m.mac.path.span().byte_range().start,
        arity: params.len(),
        valid,
        operands,
        calls: BTreeMap::new(),
    })
}

fn argument(a: &GenericArgument) -> Option<Option<bool>> {
    match a {
        GenericArgument::Const(Expr::Lit(l)) if l.attrs.is_empty() => match &l.lit {
            Lit::Bool(b) => Some(Some(b.value)),
            _ => None,
        },
        GenericArgument::Type(Type::Path(p)) if p.qself.is_none() && p.path.get_ident().is_some() => Some(None),
        GenericArgument::Const(Expr::Path(p)) if p.qself.is_none() && p.path.get_ident().is_some() => Some(None),
        _ => None,
    }
}

impl<'ast> Visit<'ast> for Guard {
    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        if let Expr::Path(p) = &*c.func
            && p.qself.is_none()
            && p.path.leading_colon.is_none()
            && p.path.segments.len() == 1
            && let seg = &p.path.segments[0]
            && seg.ident == self.name
            && let PathArguments::AngleBracketed(args) = &seg.arguments
            && args.args.len() == self.arity
            && let Some(values) = args.args.iter().map(argument).collect::<Option<Vec<_>>>()
        {
            self.calls.insert(seg.ident.span().byte_range().start, values);
        }
        syn::visit::visit_expr_call(self, c);
    }
}

impl Guard {
    fn check(&self, rows: &str) -> Result<Vec<Value>> {
        let file = self.path.display();
        let def = format!("{file}:{}", self.def);
        let site = format!("{file}:{}", self.assertion);
        let count = |s: &str| rows.lines().filter(|r| *r == s).count();
        ensure!(
            count(&format!("def\t{def}")) == 1 && count(&format!("export\t{def}")) == 0,
            "expected a private guard helper"
        );
        ensure!(
            count(&format!("assert\t{site}")) != 0
                && rows.lines().any(|l| l.starts_with(&format!("panic_text\t{site}\t"))),
            "guard is not a standard assertion"
        );
        for (arg, param) in &self.operands {
            ensure!(
                count(&format!("operand\t{file}:{arg}\t{file}:{param}")) == 1,
                "guard operand does not resolve to its Boolean parameter"
            );
        }
        let mut uses = BTreeSet::new();
        let mut covered = vec![];
        let prefix = format!("use\t{def}\t{file}:");
        for row in rows.lines().filter(|l| l.starts_with(&format!("use\t{def}\t"))) {
            let at: usize =
                row.strip_prefix(&prefix).and_then(|x| x.split_once('\t')).context("nonlocal guard use")?.0.parse()?;
            ensure!(uses.insert(at), "repeated guard use");
            let args = self.calls.get(&at).context("indirect, expanded or unsupported call of guarded function")?;
            let possible = (0..(1 << self.arity))
                .filter(|bits| args.iter().enumerate().all(|(i, x)| x.is_none_or(|b| b == (*bits & (1 << i) != 0))))
                .collect::<Vec<usize>>();
            ensure!(
                !possible.is_empty() && possible.iter().all(|bits| self.valid.contains(bits)),
                "unproved Boolean guard for {} at {file}:{at}",
                self.name
            );
            covered.push(json!({"byte":at,"arguments":args,"assignments":possible}));
        }
        ensure!(!covered.is_empty(), "guard has no resolved calls");
        Ok(covered)
    }
}

// Compare the entire expanded crate. The only permitted difference is
// changing 'const { <expanded assertion> }' into '<expanded assertion> ;'.
fn expansion(before: &[String], after: &[String], n: usize) -> Result<()> {
    let (mut i, mut j, mut changed) = (0, 0, 0);
    while i < before.len() {
        if before.get(i) == after.get(j) {
            i += 1;
            j += 1;
            continue;
        }
        ensure!(
            before[i..].starts_with(&["const".into(), "{".into(), "if".into()]),
            "unexpected expansion around Boolean guard"
        );
        let mut end = i + 2;
        let mut depth = 1;
        while depth != 0 {
            match before.get(end).context("missing guard block")?.as_str() {
                "{" => depth += 1,
                "}" => depth -= 1,
                _ => {}
            }
            end += 1;
        }
        let inner = &before[i + 2..end - 1];
        ensure!(
            after.get(j..j + inner.len()) == Some(inner) && after.get(j + inner.len()).is_some_and(|t| t == ";"),
            "changed assertion expansion"
        );
        i = end;
        j += inner.len() + 1;
        changed += 1;
    }
    ensure!(changed == n && j == after.len(), "incomplete guard expansion");
    Ok(())
}

pub(super) fn apply(src: &Path, paths: &[PathBuf], id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut guards = vec![];
    for path in paths {
        let text = fs::read_to_string(path)?;
        if !text.contains("assert") || !text.contains("bool") || !may_have_const_parameter(&text) {
            continue;
        }
        let tree = syn::parse_file(&text)?;
        for mut g in candidates(&tree).filter_map(|f| guard(path, f)) {
            g.visit_file(&tree);
            guards.push(g);
        }
    }
    if guards.is_empty() {
        return Ok(vec![]);
    }
    let mut before = vec![];
    for test in [false, true] {
        let rows = if test {
            crate::test_scope::TestScope::inspect(id, p, r, || r.forward(id, p, src, true))?
                .0
                .context("Boolean guards need all test calls")?
        } else {
            r.forward(id, p, src, false)?
        };
        let assignments = guards.iter().map(|g| g.check(&rows)).collect::<Result<Vec<_>>>()?;
        before.push((rows, assignments, tokens(&r.expansion(id, p, src, test, false)?)?));
    }
    let mut edits = vec![];
    for (i, g) in guards.iter().enumerate() {
        let mut text = fs::read_to_string(&g.path)?;
        for (pos, old, new) in [(g.keyword, "const", "     "), (g.open, "{", " "), (g.close, "}", ";")] {
            let span = pos..pos + old.len();
            ensure!(text.get(span.clone()) == Some(old), "stale Boolean guard");
            text.replace_range(span, new);
        }
        fs::write(&g.path, text)?;
        edits.push(json!({"file":g.path.strip_prefix(src)?,"byte":g.keyword,"helper":g.name,
            "arity":g.arity,"satisfying":g.valid,"library":before[0].1[i],"test":before[1].1[i]}));
    }
    let mut after = vec![];
    for (test, (old, _, expanded)) in [false, true].into_iter().zip(&before) {
        let rows = r.forward(id, p, src, test)?;
        let inventory = |text: &str| {
            let mut lines = text.lines().collect::<Vec<_>>();
            lines.sort_unstable();
            lines.join("\n")
        };
        ensure!(inventory(&rows) == inventory(old), "resolved guard references changed");
        expansion(expanded, &tokens(&r.expansion(id, p, src, test, false)?)?, guards.len())?;
        after.push(rows);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before[0].0, Some(&before[1].0), &after)?;
    Ok(vec![json!({"rule":"closed Boolean assertions","edits":edits,"tracked_references":tracked,
        "verification":"Every valuation at each direct call satisfies the original standard assertion in both configurations. Only its const block boundary changes.",
        "limit":"Private helpers and direct calls only. Nonliteral Boolean arguments are checked for both values."})])
}
