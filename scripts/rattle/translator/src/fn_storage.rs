//! Convert named function pointers to opaque pointers without an
//! integer round trip. Both the active source and macro expansions must
//! resolve unambiguously, including the type used to reify an item.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod address_tests;
pub(crate) mod c_address;
pub(crate) mod erased;
#[cfg(test)]
mod erased_tests;
mod mir;
#[cfg(test)]
mod tests;

pub fn candidate(facts: &str) -> bool {
    facts.lines().any(|line| line.starts_with("fn_storage"))
}

#[derive(Debug, PartialEq, Eq, Serialize)]
struct Site {
    end: usize,
    alias: String,
    raw: String,
    item: bool,
    expanded: bool,
    target: String,
    owners: BTreeMap<String, String>,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn plan(src: &Path, facts: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for line in facts.lines().filter(|l| l.starts_with("fn_storage")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["fn_storage_refuse", owner, reason] => bail!("opaque function pointer in {owner}: {reason}"),
            [
                "fn_storage",
                lo,
                hi,
                form @ ("direct" | "macro"),
                kind @ ("item" | "pointer"),
                name,
                raw,
                owner,
                signature,
                ty,
            ] => {
                let (path, start) = at(src, lo)?;
                let (other, end) = at(src, hi)?;
                ensure!(path == other && start < end, "invalid pointer conversion span");
                let item = *kind == "item";
                let expanded = *form == "macro";
                if !matches!(*ty, "*mut ()" | "*const ()") {
                    let (qualifier, tag) = raw.split_once(' ').context("expected a raw tagged pointer")?;
                    ensure!(
                        !expanded
                            && matches!(qualifier, "*const" | "*mut")
                            && syn::parse_str::<syn::Ident>(tag).is_ok()
                            && ty
                                .strip_prefix(qualifier)
                                .and_then(|v| v.strip_prefix(' '))
                                .is_some_and(|s| s.rsplit("::").next() == Some(tag)),
                        "invalid tagged pointer evidence"
                    );
                }
                let site = plan.entry(path).or_default().entry(start).or_insert_with(|| Site {
                    end,
                    item,
                    expanded,
                    alias: (*name).into(),
                    raw: (*raw).into(),
                    target: (*ty).into(),
                    owners: Default::default(),
                });
                ensure!(
                    site.end == end
                        && site.item == item
                        && site.expanded == expanded
                        && site.alias == *name
                        && site.raw == *raw
                        && site.target == *ty
                        && site.owners.insert((*owner).into(), (*signature).into()).is_none(),
                    "conflicting expansions of a function pointer conversion"
                );
            }
            _ => bail!("invalid pointer conversion evidence"),
        }
    }
    Ok(plan)
}

#[derive(Default)]
struct Source {
    casts: Vec<Range<usize>>,
    private: Vec<Range<usize>>,
}

impl<'ast> Visit<'ast> for Source {
    fn visit_expr_cast(&mut self, e: &syn::ExprCast) {
        self.casts.push(e.span().byte_range());
        syn::visit::visit_expr_cast(self, e);
    }
    fn visit_item_macro(&mut self, m: &syn::ItemMacro) {
        if m.mac.path.is_ident("macro_rules")
            && m.ident.is_some()
            && m.attrs
                .iter()
                .all(|a| a.path().is_ident("doc") || a.path().is_ident("cfg") || a.path().is_ident("allow"))
        {
            self.private.push(m.mac.span().byte_range());
        }
    }
}

fn replacement(original: &str, site: &Site) -> Result<String> {
    let cast = syn::parse_str::<syn::ExprCast>(original)?;
    let syn::Expr::Path(expr) = &*cast.expr else { bail!("expected a function path") };
    let target = match &*cast.ty {
        syn::Type::Path(ty) => ty.qself.is_none() && ty.path.is_ident(&*site.raw),
        syn::Type::Ptr(ty) => {
            let qualifier = if ty.mutability.is_some() { "*mut " } else { "*const " };
            matches!(&*ty.elem,syn::Type::Path(inner) if inner.qself.is_none() && site.raw.strip_prefix(qualifier).is_some_and(|tag|inner.path.is_ident(tag)))
        }
        _ => false,
    };
    ensure!(
        cast.attrs.is_empty()
            && expr.qself.is_none()
            && expr.attrs.is_empty()
            && target
            && !original.contains(['\r', '\n'])
            && !original.contains("/*")
            && !original.contains("//"),
        "opaque function pointer conversion"
    );
    let alias = syn::parse_str::<syn::Ident>(&site.alias)?;
    let raw = &site.raw;
    let mut value = original.get(expr.span().byte_range()).context("invalid function pointer expression")?.to_owned();
    if site.item {
        value.push_str(&format!(" as {alias}"));
    }
    Ok(format!("unsafe {{ ::core::mem::transmute::<{alias}, {raw}>({value}) }}"))
}

fn rewrite(src: &Path, sites: &Plan) -> Result<Vec<Value>> {
    let mut events = vec![];
    for (path, items) in sites {
        let mut text = fs::read_to_string(path)?;
        let mut syntax = Source::default();
        syntax.visit_file(&syn::parse_file(&text)?);
        let mut previous = text.len();
        for (&lo, c) in items.iter().rev() {
            let range = lo..c.end;
            let known = if c.expanded {
                syntax.private.iter().any(|m| m.start < lo && m.end > c.end)
            } else {
                syntax.casts.contains(&range)
            };
            ensure!(known && c.end <= previous, "opaque or overlapping function conversion");
            let original = text.get(range.clone()).context("invalid function conversion site")?;
            let edit = replacement(original, c)?;
            events.push(
                json!({"file":path.strip_prefix(src)?,"byte":lo,"source":original,"replacement":edit,"resolved":c}),
            );
            text.replace_range(range, &edit);
            previous = lo;
        }
        fs::write(path, text)?;
    }
    Ok(events)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let selected = plan(src, facts)?;
    ensure!(
        !selected.is_empty() && selected == plan(src, &r.discover_mode(id, p, src, !p.test)?)?,
        "function pointer conversions differ under cfg(test)"
    );
    let mut expected = BTreeMap::new();
    for site in selected.values().flat_map(|v| v.values()) {
        for owner in site.owners.keys() {
            *expected.entry((owner.as_str(), site.target.as_str())).or_insert(0usize) += 1;
        }
    }
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let edits = rewrite(src, &selected)?;
    let mut after = vec![];
    let mut allocations = vec![];
    for (test, old) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        ensure!(!candidate(&r.discover_mode(id, p, src, test)?), "remaining function-to-pointer casts");
        let current = r.qualified_mir(id, p, src, test)?;
        allocations.push(mir::compare(&old, &current, expected.clone())?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"opaque function storage","classification":"experimental","tracked_references":tracked,
        "sites":edits,"conversions":expected.values().sum::<usize>(),"renumbered_allocations":allocations,
        "verification":"Compared qualified Rust MIR in both configurations. Only the resolved pointer conversions and a bijection of allocation labels may differ.",
        "limit":"Named Rust and non-unwinding C function pointers to opaque unit or private tag pointers on x86-64 Linux. Callers remain responsible for loading a compatible function and respecting its preconditions."}))
}
