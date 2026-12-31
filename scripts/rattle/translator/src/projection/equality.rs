//! Reuse one proof of type equality when a trait's method passes
//! another declaration using the same associated default. Keep that
//! default and both generic arguments, including on its public callers.
use super::*;
use std::ops::Range;
use syn::{GenericArgument, Ident, PathArguments, TypeParamBound, WherePredicate};

#[cfg(test)]
mod tests;

pub(super) const MODULE: &str = "__bald_assoc_equal";

pub(super) fn signature_sources(plan: &Plan) -> BTreeSet<&str> {
    plan.keys().filter(|s| s.role == "signature").map(|s| s.source.as_str()).collect()
}

pub(super) fn linked(site: &Site, sources: &BTreeSet<&str>) -> bool {
    matches!(site.role.as_str(), "signature" | "field") && sources.contains(site.source.as_str())
}

pub(super) fn append(src: &Path) -> Result<()> {
    let root = src.join("lib.rs");
    let mut s = fs::read_to_string(&root).context("shared default requires a library root")?;
    s.push_str(&format!("\nmod {MODULE} {{ pub trait Same<A,B> {{}} impl<T> Same<T,T> for () {{}} }}\n"));
    syn::parse_file(&s)?;
    fs::write(root, s)?;
    Ok(())
}

fn exact(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

// Both type parameters were identified by rustc. Select the constraint
// itself, rather than replacing a spelling in an unrelated predicate,
// comment, method or body. Recheck the resolved argument order later.
fn binding<'a>(p: &'a WherePredicate, site: &Site, tr: &Ident) -> Option<&'a syn::TraitBound> {
    let WherePredicate::Type(p) = p else { return None };
    if p.lifetimes.is_some()
        || !exact(&p.bounded_ty, &site.receiver)
        || p.bounds.len() != 1
        || p.bounds.trailing_punct()
    {
        return None;
    }
    let TypeParamBound::Trait(bound) = p.bounds.first()? else { return None };
    if bound.paren_token.is_some()
        || !matches!(bound.modifier, syn::TraitBoundModifier::None)
        || bound.lifetimes.is_some()
        || bound.path.leading_colon.is_some()
        || bound.path.segments.len() != 1
    {
        return None;
    }
    let single = bound.path.segments.first()?;
    let PathArguments::AngleBracketed(args) = &single.arguments else { return None };
    if single.ident != *tr || args.colon2_token.is_some() || args.args.len() != 1 {
        return None;
    }
    let GenericArgument::AssocType(eq) = args.args.first()? else { return None };
    (eq.generics.is_none() && eq.ident == site.item && exact(&eq.ty, &site.param)).then_some(bound)
}

pub(super) fn predicate(
    text: &str,
    params: &Generics,
    site: &Site,
    tr: &Ident,
    projection: &str,
) -> Result<(Range<usize>, String)> {
    let mut constraints = params.where_clause.iter().flat_map(|w| &w.predicates).filter_map(|p| binding(p, site, tr));
    let span = constraints
        .next()
        .context("shared default needs one direct associated equality in a where clause")?
        .span()
        .byte_range();
    ensure!(constraints.next().is_none(), "multiple equality predicates");
    let old = &text[span.clone()];
    ensure!(
        !old.contains(['\n', '\r']) && !old.contains("//") && !old.contains("/*"),
        "multiline or commented equality predicate"
    );
    let new = format!("{tr}, (): crate::{MODULE}::Same<{projection}, {}>", site.param);
    Ok((span, new))
}
