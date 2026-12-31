//! Rattle also considers Drop::drop when resolving some static trait
//! functions. Spell out the trait selected by rustc, checking the final MIR.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};
use syn::{Expr, Item, PathArguments, TraitItem, spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Calls(BTreeMap<usize, (usize, String)>);
impl<'a> Visit<'a> for Calls {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if let Expr::Path(p) = &*e.func
            && p.attrs.is_empty()
            && p.qself.is_none()
            && p.path.leading_colon.is_none()
            && p.path.segments.len() == 2
            && p.path.segments[1].ident == "drop"
            && p.path.segments.iter().all(|s| matches!(s.arguments, PathArguments::None))
        {
            let r = p.span().byte_range();
            self.0.insert(r.start, (r.end, p.path.segments[0].ident.to_string()));
        }
        syn::visit::visit_expr_call(self, e);
    }
}

pub(crate) fn apply(
    src: &Path,
    input: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    records: &str,
) -> Result<Vec<Value>> {
    let mut by_file = BTreeMap::new();
    let parse = |s: &str| -> Option<(std::path::PathBuf, usize)> {
        let (file, b) = s.rsplit_once(':')?;
        Some((Path::new(file).to_owned(), b.parse().ok()?))
    };
    for line in records.lines() {
        let parts = line.split('\t').collect::<Vec<_>>();
        let ["associated", "method", parent, decl, lo, hi] = parts.as_slice() else { continue };
        let (Some((path, at)), Some((file, member)), Some((a, l)), Some((b, h))) =
            (parse(parent), parse(decl), parse(lo), parse(hi))
        else {
            continue;
        };
        if path == a && path == b && path == file && path.starts_with(input) {
            by_file.entry(path).or_insert_with(Vec::new).push((at, member, l, h));
        }
    }
    let mut edits = BTreeMap::new();
    for (path, uses) in by_file {
        ensure!(path.canonicalize()?.starts_with(input.canonicalize()?), "method outside input");
        let file = src.join(path.strip_prefix(input)?);
        ensure!(file.canonicalize()?.starts_with(src.canonicalize()?), "method outside staging");
        let text = fs::read_to_string(&file)?;
        if !text.contains("drop") {
            continue;
        }
        let parsed = syn::parse_file(&text)?;
        let mut calls = Calls::default();
        calls.visit_file(&parsed);
        for item in parsed.items {
            let Item::Trait(t) = item else { continue };
            if !t.generics.params.is_empty() {
                continue;
            }
            for item in t.items {
                let TraitItem::Fn(f) = item else { continue };
                if f.sig.ident != "drop" || f.sig.receiver().is_some() {
                    continue;
                }
                for &(at, member, lo, hi) in &uses {
                    if at == t.ident.span().byte_range().start
                        && member == f.sig.ident.span().byte_range().start
                        && let Some((end, name)) = calls.0.get(&lo)
                        && *end == hi
                    {
                        let output = format!("<{name} as {}>::drop", t.ident);
                        ensure!(edits.insert((file.clone(), lo, hi), output).is_none(), "ambiguous static call");
                    }
                }
            }
        }
    }
    if edits.is_empty() {
        return Ok(vec![]);
    }
    let mir = resolver.mir(id, p, src)?;
    let mut changes = vec![];
    for ((path, lo, hi), output) in edits.into_iter().rev() {
        let mut text = fs::read_to_string(&path)?;
        let original = text.get(lo..hi).context("invalid static call span")?;
        changes.push(json!({"classification":"compatibility","rule":"qualified static trait call",
            "file":path.strip_prefix(src)?,"byte":lo,"input":original,"output":output,"verification":"identical Rust MIR"}));
        text.replace_range(lo..hi, &output);
        fs::write(path, text)?;
    }
    ensure!(mir == resolver.mir(id, p, src)?, "qualifying a static trait call changed Rust MIR");
    Ok(changes)
}
