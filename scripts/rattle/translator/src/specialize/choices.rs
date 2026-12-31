//! Keep an ordinary generic function intact when its constant only
//! selects literals. The condition is a Boolean const parameter, so a
//! concrete instantiation has no run-time input to this decision.
use super::{Package, Resolver, candidates, may_have_const_parameter};
use crate::expansion::tokens;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{Block, Expr, Lit, Stmt, spanned::Spanned};

#[cfg(test)]
mod tests;

struct Choice {
    file: PathBuf,
    at: usize,
    condition: usize,
    param: usize,
    name: String,
}

fn single(block: &Block) -> Option<&Expr> {
    let [Stmt::Expr(expr, None)] = block.stmts.as_slice() else { return None };
    Some(expr)
}

// There is no evaluation that can panic, take a borrow of a temporary,
// observe an address, run user code or move a value. In particular, no
// casts, unary operators, arbitrary const items, arrays or promotions.
fn literal(e: &Expr) -> bool {
    match e {
        Expr::Tuple(t) => t.attrs.is_empty() && t.elems.iter().all(literal),
        Expr::Lit(l) if l.attrs.is_empty() => {
            matches!(l.lit, Lit::Int(_) | Lit::Bool(_) | Lit::Char(_) | Lit::Byte(_) | Lit::Str(_))
        }
        _ => false,
    }
}

fn candidate(file: &Path, init: &Expr, param: &syn::Ident) -> Option<Choice> {
    let Expr::Const(c) = init else { return None };
    let Expr::If(branch) = single(&c.block)? else { return None };
    let Expr::Path(condition) = branch.cond.as_ref() else { return None };
    let Expr::Block(no) = branch.else_branch.as_ref()?.1.as_ref() else { return None };
    if !c.attrs.is_empty()
        || !branch.attrs.is_empty()
        || !condition.attrs.is_empty()
        || condition.qself.is_some()
        || !condition.path.is_ident(param)
        || !no.attrs.is_empty()
        || no.label.is_some()
        || !literal(single(&branch.then_branch)?)
        || !literal(single(&no.block)?)
    {
        return None;
    }
    Some(Choice {
        file: file.to_owned(),
        at: c.const_token.span.byte_range().start,
        condition: condition.span().byte_range().start,
        param: param.span().byte_range().start,
        name: param.to_string(),
    })
}

fn plan(paths: &[PathBuf]) -> Result<Vec<Choice>> {
    let mut out = vec![];
    for file in paths {
        let text = fs::read_to_string(file)?;
        if !text.contains("bool") || !text.contains("if") || !may_have_const_parameter(&text) {
            continue;
        }
        let tree = syn::parse_file(&text)?;
        for f in candidates(&tree) {
            let mut params = f.sig.generics.const_params();
            let Some(p) = params.next() else { continue };
            if params.next().is_some()
                || !p.attrs.is_empty()
                || &text[p.ty.span().byte_range()] != "bool"
                || !f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
                || f.sig.constness.is_some()
            {
                continue;
            }
            for stmt in &f.block.stmts {
                if let Stmt::Local(local) = stmt
                    && local.attrs.is_empty()
                    && let Some(init) = &local.init
                    && init.diverge.is_none()
                    && let Some(choice) = candidate(file, &init.expr, &p.ident)
                {
                    out.push(choice);
                }
            }
        }
    }
    Ok(out)
}

fn checked_expansion(old: &[String], new: &[String], mut counts: BTreeMap<&str, usize>) -> Result<()> {
    let mut a = old.iter().map(String::as_str).peekable();
    for part in new {
        if a.peek() != Some(&part.as_str()) {
            ensure!(
                a.next() == Some("const") && part == "{" && a.next() == Some("{"),
                "expanded literal choice changed"
            );
            let mut tail = a.clone();
            ensure!(tail.next() == Some("if"), "missing literal conditional");
            let name = tail.next().context("missing literal condition")?;
            let count = counts.get_mut(name).context("unexpected literal condition")?;
            *count = count.checked_sub(1).context("extra literal condition")?;
        } else {
            a.next();
        }
    }
    ensure!(a.next().is_none() && counts.values().all(|&n| n == 0), "incomplete literal choice expansion");
    Ok(())
}

fn evidence(rows: &str, choices: &[Choice]) -> Result<Vec<String>> {
    let mut found = BTreeMap::new();
    for row in rows.lines() {
        if let Some(data) = row.strip_prefix("choice_types\t") {
            let fields = data.splitn(3, '\t').collect::<Vec<_>>();
            let [site, decl, types] = fields.as_slice() else { anyhow::bail!("malformed const condition") };
            if *site == "expanded" {
                continue;
            }
            ensure!(found.insert((*site, *decl), *types).is_none(), "ambiguous const condition");
        }
    }
    choices
        .iter()
        .map(|c| {
            let site = format!("{}:{}", c.file.display(), c.condition);
            let decl = format!("{}:{}", c.file.display(), c.param);
            let ty =
                found.get(&(site.as_str(), decl.as_str())).context("unresolved or shadowed Boolean const parameter")?;
            let parts = ty.split('\t').collect::<Vec<_>>();
            ensure!(parts.len() == 4 && parts[1..].iter().all(|&t| t == parts[0]), "coerced literal choice");
            Ok(parts[0].to_owned())
        })
        .collect()
}

pub(super) fn apply(src: &Path, paths: &[PathBuf], id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let choices = plan(paths)?;
    if choices.is_empty() {
        return Ok(vec![]);
    }
    let mut before = vec![];
    let mut counts = BTreeMap::new();
    for c in &choices {
        *counts.entry(c.name.as_str()).or_default() += 1;
    }
    for test in [false, true] {
        let rows = r.forward(id, p, src, test)?;
        let types = evidence(&rows, &choices)?;
        before.push((rows, types, tokens(&r.expansion(id, p, src, test, false)?)?));
    }
    let mut edits = vec![];
    for (i, c) in choices.iter().enumerate() {
        let mut text = fs::read_to_string(&c.file)?;
        ensure!(text.get(c.at..c.at + 5) == Some("const"), "expected inline const");
        // The ordinary block keeps every other token at its original
        // byte, line and column, even inside a macro elsewhere in the body.
        text.replace_range(c.at..c.at + 5, "     ");
        fs::write(&c.file, text)?;
        edits.push(json!({"file":c.file.strip_prefix(src)?,"byte":c.at,"parameter":c.name,
            "declaration":c.param,"condition":c.condition,"types":[before[0].1[i],before[1].1[i]]}));
    }
    let mut after = vec![];
    let mut records = vec![];
    for (test, (original, types, expanded)) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        let rows = r.forward(id, p, src, test)?;
        ensure!(&evidence(&rows, &choices)? == types, "literal choice type changed");
        let sorted = |s: &str| {
            let mut v = s.lines().collect::<Vec<_>>();
            v.sort_unstable();
            v.join("\n")
        };
        let inventory = sorted(original);
        ensure!(inventory == sorted(&rows), "resolved references changed around literal choice");
        records.push(inventory.lines().count());
        checked_expansion(expanded, &tokens(&r.expansion(id, p, src, test, false)?)?, counts.clone())?;
        after.push(rows);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before[0].0, Some(&before[1].0), &after)?;
    Ok(vec![json!({"rule":"Boolean literal choices","classification":"experimental","edits":edits,
        "tracked_references":tracked,"fixed_width":true,"verification":"Resolved Boolean parameter, both arm types, expression type, compiler references and exact expansion except for const in library and test builds.",
        "limit":"Whole local initializer with literal arms. The optimizer must fold the branch after instantiation.",
        "compiler_records":records})])
}
