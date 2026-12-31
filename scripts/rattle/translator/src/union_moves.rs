//! An immediate read of the other arm of a local C union of two
//! ManuallyDrops. The source value moves once. The original size check
//! stays before that move, so a failing check still drops its argument.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, Item, Stmt, spanned::Spanned};

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    file: PathBuf,
    name: usize,
    start: usize,
    end: usize,
}

#[derive(Default)]
struct Evidence {
    moves: BTreeSet<Site>,
    definitions: BTreeSet<String>,
}

fn evidence(src: &Path, trace: &str) -> Result<Evidence> {
    let mut data = Evidence::default();
    let root = src.canonicalize()?;
    for line in trace.lines().filter(|line| line.starts_with("move_bits\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, kind @ ("union" | "copy"), label, start, end, hash] = fields.as_slice() else {
            bail!("unknown union move evidence")
        };
        let (file, name) = label.rsplit_once(':').context("invalid definition location")?;
        let offset = |site: &str| -> Result<usize> {
            let (path, n) = site.rsplit_once(':').context("invalid move boundary")?;
            ensure!(file == path, "move spans different source files");
            Ok(n.parse()?)
        };
        let file_path = Path::new(file);
        ensure!(file_path.canonicalize()?.starts_with(&root), "move outside staged source");
        let site = Site {
            file: file_path.strip_prefix(src)?.to_owned(),
            name: name.parse()?,
            start: offset(start)?,
            end: offset(end)?,
        };
        ensure!(site.name < site.start && site.start < site.end, "invalid move offsets");
        ensure!(data.definitions.insert(hash.to_string()), "ambiguous move definition");
        if *kind == "union" {
            ensure!(data.moves.insert(site), "ambiguous move site");
        }
    }
    Ok(data)
}

// HIR is authoritative about types, binders and standard library identity.
// The unexpanded syntax must also be just that expression: inactive statements,
// attributes and macro-generated helpers must not disappear.
fn rewrite(original: &str) -> Result<String> {
    let parsed = syn::parse_str::<syn::Block>(original)?;
    let [Stmt::Item(Item::Union(local)), Stmt::Macro(check), Stmt::Expr(Expr::Call(outer), None)] =
        parsed.stmts.as_slice()
    else {
        bail!("expected a local union, assert and immediate read")
    };
    ensure!(check.attrs.is_empty() && check.semi_token.is_some(), "conditional size check");
    let [attr] = local.attrs.as_slice() else { bail!("unexpected local union attributes") };
    ensure!(attr.path().is_ident("repr") && attr.parse_args::<syn::Ident>()?=="C"
        && local.fields.named.len()==2 && local.fields.named.iter().all(|f|f.attrs.is_empty())
        && local.generics.params.len()==2
        && local.generics.params.iter().all(|p| matches!(p,syn::GenericParam::Type(t) if t.attrs.is_empty() && t.bounds.is_empty() && t.default.is_none()))
        && local.generics.where_clause.is_none(),
        "expected two plain fields and type parameters in a repr(C) union");
    let Some(Expr::Field(projection)) = outer.args.first() else { bail!("expected a direct union read") };
    let Expr::Struct(literal) = projection.base.as_ref() else { bail!("expected direct union construction") };
    let field = literal.fields.first().context("missing initializer")?;
    ensure!(
        outer.args.len() == 1
            && outer.attrs.is_empty()
            && projection.attrs.is_empty()
            && literal.attrs.is_empty()
            && literal.fields.len() == 1
            && field.attrs.is_empty()
            && literal.rest.is_none()
            && matches!(&field.expr,Expr::Call(c) if c.attrs.is_empty() && c.args.len()==1 && matches!(c.args.first(),Some(Expr::Path(p)) if p.attrs.is_empty())),
        "unexpected syntax in union projection"
    );
    let declaration = local.span().byte_range();
    let read = projection.span().byte_range();
    let init = field.expr.span().byte_range();
    ensure!(
        declaration.end <= read.start && read.start <= init.start && init.end <= read.end && read.end <= original.len(),
        "ambiguous projection spans"
    );
    let part = |span: Range<usize>| original.get(span).context("invalid move span");
    // The original unsafe context and ManuallyDrop::into_inner are
    // preserved. A Copy bound on either arm would be incorrect here.
    let copy = format!("::core::mem::transmute_copy(&{})", part(init)?);
    let mut updated = original.to_owned();
    updated.replace_range(read, &copy);
    updated.replace_range(declaration, "/* The local repr(C) union was lowered to a by-value prefix move. */");
    Ok(updated)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let inspect = |test| evidence(src, &r.union_moves(id, p, src, test)?);
    let lib = inspect(false)?;
    let tests = inspect(true)?;
    ensure!(lib.moves == tests.moves, "union moves differ in test mode");
    ensure!(!lib.moves.is_empty(), "no checked local repr(C) union move");
    let mut files = BTreeMap::<_, Vec<_>>::new();
    for site in &lib.moves {
        files.entry(&site.file).or_default().push(site);
    }
    let mut sites = vec![];
    for (file, mut uses) in files {
        let path = src.join(file);
        let mut text = fs::read_to_string(&path)?;
        uses.sort_by_key(|site| site.start);
        let mut limit = text.len();
        for site in uses.into_iter().rev() {
            ensure!(site.end <= limit, "overlapping union moves");
            let span = site.start..site.end;
            let body = rewrite(text.get(span.clone()).context("invalid move body")?)?;
            text.replace_range(span, &body);
            limit = site.start;
            sites.push(json!({"file":file,"byte":site.name}));
        }
        fs::write(path, text)?;
    }
    for (test, before) in [(false, lib), (true, tests)] {
        let after = inspect(test)?;
        ensure!(
            after.moves.is_empty() && after.definitions == before.definitions,
            "could not match every move to the checked core::mem::transmute_copy definition"
        );
    }
    Ok(json!({"rule":"local union move","classification":"experimental","sites":sites,
        "verification":"rustc checked the size guard, C union layout, direct local binding and ManuallyDrop calls before and after lowering, with the same definition identities in each mode",
        "limit":"The original unsafe code must still establish validity and ownership of the destination bytes. Rattle requires a transmute_copy proof."}))
}

#[cfg(test)]
mod tests;
