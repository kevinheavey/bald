//! Rust reifies a function item before casting it to usize. Rattle sees
//! a closure unless given a function pointer first. Use the library's
//! function-address operation, keeping the same item and signature.
#[cfg(test)]
mod tests;

use crate::{
    graph::{Package, ident},
    resolve::Resolver,
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[derive(Debug, PartialEq, Eq)]
struct Cast {
    arity: usize,
    item: bool,
    original: String,
}
type Inventory = BTreeMap<PathBuf, BTreeMap<(usize, usize), Cast>>;

pub(super) fn candidate(records: &str) -> bool {
    records.lines().any(|l| l.starts_with("function-address\t"))
}

fn inventory(src: &Path, records: &str) -> Result<Inventory> {
    let mut sites = Inventory::new();
    for line in records.lines().filter(|l| l.starts_with("function-address\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, start, end, kind, "true", arity, ty] = fields.as_slice() else {
            bail!("unsupported function address signature")
        };
        let (file, lo) = at(src, start).context("expanded function address")?;
        let (other, hi) = at(src, end).context("expanded function address")?;
        let item = match *kind {
            "item" => true,
            "pointer" => false,
            _ => bail!("unsupported function address adjustment"),
        };
        let cast = Cast { arity: arity.parse()?, item, original: (*ty).to_owned() };
        ensure!(
            file == other && lo < hi && sites.entry(file).or_default().insert((lo, hi), cast).is_none(),
            "ambiguous function address site"
        );
    }
    ensure!(!sites.is_empty(), "missing resolved function address");
    Ok(sites)
}

#[derive(Default)]
struct Source(BTreeSet<(usize, usize)>);
impl<'a> Visit<'a> for Source {
    fn visit_expr(&mut self, e: &'a syn::Expr) {
        let mut inner = e;
        while let syn::Expr::Paren(p) = inner {
            if !p.attrs.is_empty() {
                break;
            }
            inner = &p.expr;
        }
        if matches!(inner, syn::Expr::Cast(_)) {
            let r = e.span().byte_range();
            self.0.insert((r.start, r.end));
        }
        syn::visit::visit_expr(self, e);
    }
}

fn render(input: &str, cast: &Cast) -> Result<String> {
    let mut expr = syn::parse_str::<syn::Expr>(input)?;
    while let syn::Expr::Paren(p) = expr {
        ensure!(p.attrs.is_empty(), "attributes on function address");
        expr = *p.expr;
    }
    let syn::Expr::Cast(c) = expr else { bail!("expected function address cast") };
    ensure!(
        c.attrs.is_empty() && matches!(&*c.ty,syn::Type::Path(t) if t.qself.is_none() && t.path.is_ident("usize")),
        "unsupported function address target"
    );
    // Expression paths cover item aliases, functions passed as parameters
    // and locals. Reject expressions that can change evaluation context.
    ensure!(matches!(&*c.expr,syn::Expr::Path(p) if p.attrs.is_empty()), "unsupported function address operand");
    let value = input.get(c.expr.span().byte_range()).context("invalid function address operand")?;
    let suffix = if cast.item { format!(" as fn({}) -> _", vec!["_"; cast.arity].join(", ")) } else { String::new() };
    let output = format!("::core::ptr::fn_addr({value}{suffix})");
    ensure!(input.matches('\n').count() == output.matches('\n').count(), "multiline function address");
    syn::parse_str::<syn::Expr>(&output)?;
    Ok(output)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    ensure!(
        p.edition != "2015" && id != "core" && !p.deps.iter().any(|d| ident(d) == "core"),
        "ambiguous core path for function addresses"
    );
    crate::script::check_staged_locations(src, id, p, r)?;
    let read = |test| inventory(src, &r.discover_mode(id, p, src, test)?);
    let sites = read(false)?;
    ensure!(sites == read(true)?, "function addresses differ under cfg(test)");
    let mut changes = vec![];
    for (file, spans) in sites {
        let mut source = fs::read_to_string(&file)?;
        let mut syntax = Source::default();
        syntax.visit_file(&syn::parse_file(&source)?);
        let mut last = source.len();
        for ((lo, hi), cast) in spans.into_iter().rev() {
            ensure!(hi <= last && syntax.0.contains(&(lo, hi)), "opaque macro or nested function address");
            let input = source.get(lo..hi).context("invalid function address coordinates")?;
            let replacement = render(input, &cast)?;
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"before":input,"after":replacement,
                "type":cast.original,"reified":cast.item,"arity":cast.arity}));
            source.replace_range(lo..hi, &replacement);
            last = lo;
        }
        fs::write(file, source)?;
    }
    Ok(json!({"rule":"function address","classification":"experimental","sites":changes,
        "verification":"Rust resolved the function item or pointer and safe Rust ABI in both modes. Rattle checks the inferred pointer signature.",
        "limit":"Address values are specific to a linked image. No guarantee of unique addresses or of pointer reconstruction from integers."}))
}
