//! Move from an owned boxed field only inside the matching arm. Rattle
//! otherwise considers the whole input moved on the failure path.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{ext::IdentExt, spanned::Spanned};

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    owner: String,
    place: String,
    variant: String,
    binding: String,
    reads: usize,
}
type Sites = BTreeMap<(PathBuf, usize), Site>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("owned_variant\tmove\t"))
}

fn sites(src: &Path, rows: &str, phase: &str) -> Result<Sites> {
    let mut result = Sites::new();
    for line in rows.lines().filter(|line| line.starts_with("owned_variant\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["owned_variant", state, lo, hi, owner, place, variant, binding, n] = fields[..] else {
            bail!("invalid owned variant record")
        };
        if state != phase {
            continue;
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        let reads = n.parse()?;
        ensure!(file == other && start < end && reads > 0, "invalid owned variant site");
        let site = Site {
            end,
            owner: owner.into(),
            place: place.into(),
            variant: variant.into(),
            binding: binding.into(),
            reads,
        };
        ensure!(result.insert((file, start), site).is_none(), "duplicate owned variant site");
    }
    Ok(result)
}
fn edit(source: &str, binding: &str) -> Result<String> {
    let expr = syn::parse_str::<syn::ExprIf>(source)?;
    let syn::Expr::Let(test) = &*expr.cond else { bail!("expected a single let") };
    let syn::Pat::TupleStruct(pat) = &*test.pat else { bail!("expected a variant") };
    let Some(syn::Pat::Ident(name)) = pat.elems.first() else { bail!("expected a move") };
    let syn::Expr::Field(field) = &*test.expr else { bail!("expected a direct field") };
    let syn::Expr::Field(boxed) = &*field.base else { bail!("expected a nested field") };
    let syn::Expr::Path(root) = &*boxed.base else { bail!("expected an owned local") };
    let [syn::Stmt::Expr(syn::Expr::Path(result), None)] = expr.then_branch.stmts.as_slice() else {
        bail!("expected the moved value")
    };
    ensure!(
        expr.attrs.is_empty()
            && test.attrs.is_empty()
            && pat.attrs.is_empty()
            && pat.qself.is_none()
            && pat.elems.len() == 1
            && name.ident.unraw() == binding
            && name.attrs.is_empty()
            && name.by_ref.is_none()
            && name.mutability.is_none()
            && name.subpat.is_none()
            && pat.path.segments.iter().all(|s| s.arguments.is_empty())
            && result.attrs.is_empty()
            && result.qself.is_none()
            && result.path.is_ident(&name.ident)
            && field.attrs.is_empty()
            && boxed.attrs.is_empty()
            && root.attrs.is_empty()
            && root.qself.is_none()
            && root.path.get_ident().is_some()
            && expr.else_branch.is_some(),
        "indirect or conditional boxed move"
    );
    let open = expr.then_branch.brace_token.span.open().byte_range().end;
    let head = &source[..open];
    // Only expand the first line, which has no calls. Keep the locations
    // of all pre-existing operations (including those in the fallback).
    ensure!(
        !head.contains(['\n', '\r'])
            && !head.contains("/*")
            && !head.contains("//")
            && source[open..result.span().byte_range().start].contains('\n'),
        "boxed move shares a line with other operations"
    );
    let mut text = source.to_owned();
    let pattern = &source[test.pat.span().byte_range()];
    let place = &source[test.expr.span().byte_range()];
    let moved = format!(" let {pattern} = {place} else {{ ::core::unreachable!() }};");
    text.insert_str(open, &moved);
    text.insert(test.expr.span().byte_range().start, '&');
    text.replace_range(name.ident.span().byte_range(), "_");
    Ok(text)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let planned = sites(src, rows, "move")?;
    ensure!(
        !planned.is_empty() && planned == sites(src, &r.discover_mode(id, p, src, !p.test)?, "move")?,
        "different boxed moves in tests"
    );
    let mut changes = vec![];
    let mut expected = Sites::new();
    let mut files = BTreeMap::<PathBuf, Vec<_>>::new();
    for ((file, start), site) in planned {
        files.entry(file).or_default().push((start, site));
    }
    for (file, targets) in files {
        let source = fs::read_to_string(&file)?;
        let mut output = String::with_capacity(source.len());
        let mut cursor = 0;
        for (start, mut site) in targets {
            output.push_str(source.get(cursor..start).context("overlapping boxed moves")?);
            let new_start = output.len();
            let replacement = edit(source.get(start..site.end).context("invalid boxed move")?, &site.binding)?;
            output.push_str(&replacement);
            cursor = site.end;
            site.end = output.len();
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":start,"owner":site.owner,
                "variant":site.variant,"field":site.place,"binding":site.binding,"fallback_uses":site.reads}));
            expected.insert((file.clone(), new_start), site);
        }
        output.push_str(&source[cursor..]);
        syn::parse_file(&output)?;
        fs::write(file, output)?;
    }
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let actual = sites(src, &rows, "guard")?;
        ensure!(
            !candidate(&rows) && expected.iter().all(|(k, v)| actual.get(k) == Some(v)),
            "changed guarded move or fallback"
        );
    }
    Ok(json!({"classification":"experimental","rule":"guarded boxed variant",
        "limit":"Only a move through a built-in Box with the original fallback uses. No general equivalence check for arbitrary match guards.",
        "sites":changes,
        "verification":"Rechecked built-in Box projection, variant, moved binding and retained uses of the owned argument in both Rust modes."}))
}
