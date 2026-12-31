//! Translate one immutable C pointer load without copying the data it
//! points to. Rust resolves the slot and the use in both configurations.
//! All unchecked platform assumptions remain visible in native.json.
use crate::{graph::Package, projection::Executable, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, ForeignItem, Item, Pat, Stmt, Type, visit::Visit};
mod host;
#[cfg(test)]
mod tests;

#[derive(PartialEq, Eq, Debug)]
struct Site {
    file: PathBuf,
    decl: usize,
    at: usize,
    symbol: String,
    kind: String,
}

fn site(src: &Path, rows: &str) -> Result<Site> {
    let mut terms = rows.lines().filter_map(|r| r.strip_prefix("pointer_read\t"));
    let fields = terms.next().context("missing C pointer read")?.split('\t').collect::<Vec<_>>();
    let [decl, read, name, kind] = fields.as_slice() else { bail!("invalid C pointer record") };
    let (file, start) = at(src, decl)?;
    let (path, at) = at(src, read)?;
    ensure!(
        terms.next().is_none()
            && file == path
            && start < at
            && matches!(*kind, "i8" | "u8")
            && !name.starts_with("__bald_")
            && name.is_ascii()
            && syn::parse_str::<syn::Ident>(name).is_ok(),
        "expected one distinct local C pointer read"
    );
    Ok(Site { file, decl: start, at, symbol: name.to_string(), kind: kind.to_string() })
}

// The first two statements must declare the slot, then load it into
// an immutable local. Keep the original type, unsafe block and comments.
fn form(item: &syn::ItemFn, s: &Site) -> Option<(Range<usize>, usize)> {
    let [Stmt::Item(Item::ForeignMod(block)), Stmt::Local(local), ..] = item.block.stmts.as_slice() else {
        return None;
    };
    let [ForeignItem::Static(symbol)] = block.items.as_slice() else { return None };
    let Type::Ptr(t) = &*symbol.ty else { return None };
    let Pat::Ident(binding) = &local.pat else { return None };
    let init = local.init.as_ref()?;
    let Expr::Unsafe(body) = &*init.expr else { return None };
    let [Stmt::Expr(Expr::Path(path), None)] = body.block.stmts.as_slice() else { return None };
    let ident = path.path.get_ident()?;
    if !item.sig.generics.params.is_empty()
        || item.sig.asyncness.is_some()
        || item.sig.constness.is_some()
        || !block.attrs.is_empty()
        || block.unsafety.is_none()
        || block.abi.name.as_ref()?.value() != "C"
        || !symbol.attrs.is_empty()
        || !matches!(symbol.vis, syn::Visibility::Inherited)
        || !matches!(symbol.mutability, syn::StaticMutability::None)
        || t.const_token.is_none()
        || t.mutability.is_some()
        || !matches!(&*t.elem, Type::Path(_))
        || !local.attrs.is_empty()
        || !binding.attrs.is_empty()
        || binding.by_ref.is_some()
        || binding.mutability.is_some()
        || binding.subpat.is_some()
        || init.diverge.is_some()
        || !body.attrs.is_empty()
        || !path.attrs.is_empty()
        || path.qself.is_some()
        || symbol.ident != s.symbol
        || *ident != s.symbol
        || symbol.ident.span().byte_range().start != s.decl
        || ident.span().byte_range().start != s.at
    {
        return None;
    }
    Some((
        symbol.static_token.span.byte_range().start..symbol.colon_token.span.byte_range().end,
        ident.span().byte_range().end,
    ))
}

fn occurrences(tokens: proc_macro2::TokenStream, symbol: &str) -> usize {
    use proc_macro2::TokenTree as T;
    use syn::ext::IdentExt;
    tokens
        .into_iter()
        .map(|token| match token {
            T::Group(g) => occurrences(g.stream(), symbol),
            T::Ident(id) => usize::from(id.unraw() == symbol),
            _ => 0,
        })
        .sum()
}

fn rewrite(s: &Site, getter: &str) -> Result<()> {
    struct Find<'a>(&'a Site, Vec<(Range<usize>, usize)>);
    impl<'ast> Visit<'ast> for Find<'_> {
        fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
            if let Some(edit) = form(f, self.0) {
                self.1.push(edit)
            }
            syn::visit::visit_item_fn(self, f)
        }
    }
    let mut text = fs::read_to_string(&s.file)?;
    let mut find = Find(s, vec![]);
    find.visit_file(&syn::parse_file(&text)?);
    let [(declaration, end)] = find.1.as_slice() else {
        bail!("expected one private C block followed by a single immutable pointer load")
    };
    let tokens = text.parse().map_err(|_| anyhow::anyhow!("invalid foreign pointer source"))?;
    let fragment = &text[declaration.clone()];
    ensure!(
        !text.contains(getter)
            && occurrences(tokens, &s.symbol) == 2
            && !fragment.contains(['\n', '/'])
            && text[s.at..*end] == s.symbol
            && text[s.decl..].starts_with(&s.symbol),
        "ambiguous C pointer reference or accessor collision"
    );
    text.replace_range(s.at..*end, &format!("{getter}()"));
    text.replace_range(declaration.clone(), &format!("fn {getter}() ->"));
    syn::parse_file(&text)?;
    fs::write(&s.file, text)?;
    Ok(())
}

#[derive(Debug, Eq, PartialEq)]
struct Destination {
    owner: String,
    local: usize,
}
fn collect(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    step: &str,
    symbol: &str,
    kind: &str,
) -> Result<(Executable, Destination)> {
    let mode = format!("--bald-pointer={step}:{symbol}");
    let mut expected = None;
    let bodies = Executable::collect(|test, remap| {
        let rows = r.body_fingerprints(id, p, src, test, remap, (3, &mode))?;
        let mut reports = rows.lines().filter_map(|row| row.strip_prefix("pointer_input\t"));
        let fields = reports
            .next()
            .context("unsupported C pointer load or foreign call in MIR")?
            .split('\t')
            .collect::<Vec<_>>();
        let [stage, slot, owner, result, local] = fields.as_slice() else { bail!("invalid pointer read evidence") };
        let dest = Destination { owner: owner.to_string(), local: local.parse()? };
        ensure!(
            *stage == step
                && *slot == symbol
                && *result == kind
                && reports.next().is_none()
                && expected.as_ref().is_none_or(|prev| *prev == dest),
            "different C pointer destination"
        );
        expected = Some(dest);
        Ok(rows.split_inclusive('\n').filter(|line| !line.starts_with("pointer_input\t")).collect())
    })?;
    Ok((bodies, expected.context("missing C pointer destination")?))
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, String, Value)> {
    ensure!(p.profile["debug_assertions"] == false, "foreign pointer loads need the release profile");
    let inspect = |test| site(src, &r.discover_mode(id, p, src, test)?);
    let s = inspect(false)?;
    ensure!(s == inspect(true)?, "foreign pointer read differs under cfg(test)");
    let digest = digest_bytes(format!("{id}\0{}\0{}\0{}", crate::emit::hash(src)?, s.symbol, s.kind).as_bytes());
    let getter = format!("__bald_pointer_{}", &digest[..32]);
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let (before, old) = collect(src, id, p, r, "read", &s.symbol, &s.kind)?;
    rewrite(&s, &getter)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
    }
    let (after, new) = collect(src, id, p, r, "call", &getter, &s.kind)?;
    ensure!(old == new, "foreign pointer destination changed");
    let verified = before.verify(
        &after,
        src,
        p,
        "foreign pointer load",
        json!({"mir_opt_level":3,"owner":old.owner,"destination":old.local}),
    )?;
    let (rules, dependency, record) =
        host::build(src.parent().context("missing pointer stage")?, &getter, &s.symbol, &s.kind)?;
    let change = json!({"classification":"foreign","rule":"foreign pointer load","file":s.file.strip_prefix(src)?,
        "declaration":s.decl,"byte":s.at,"symbol":s.symbol,"accessor":getter,"kind":s.kind,"native":record,
        "verification":verified,"limit":"Single initial read of an immutable C byte pointer. The program retains responsibility for the external pointer and its lifetime."});
    Ok((rules, dependency, change))
}
