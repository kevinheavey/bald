use super::*;
use syn::{AngleBracketedGenericArguments, Generics, PathArguments, Type, TypeParamBound, WherePredicate};

pub(super) fn plain(t: &Type) -> Result<&syn::Ident> {
    let Type::Path(path) = t else { bail!("expected a simple type") };
    ensure!(path.qself.is_none(), "qualified cycle parameter");
    path.path.get_ident().context("expected a single type name")
}

pub(super) fn arguments(p: &syn::Path) -> Result<&AngleBracketedGenericArguments> {
    let [seg] = p.segments.iter().collect::<Vec<_>>()[..] else { bail!("expected a local record reference") };
    let PathArguments::AngleBracketed(args) = &seg.arguments else { bail!("missing record type arguments") };
    ensure!(p.leading_colon.is_none() && args.colon2_token.is_none(), "qualified record reference");
    Ok(args)
}

pub(super) fn pair(t: &Type, name: &syn::Ident) -> Result<(String, String)> {
    let Type::Path(path) = t else { bail!("expected a named record") };
    let args = arguments(&path.path)?;
    ensure!(
        path.qself.is_none() && path.path.segments[0].ident == *name && args.args.len() == 2,
        "different record reference"
    );
    let arg = |i: usize| -> Result<String> {
        let syn::GenericArgument::Type(t) = &args.args[i] else { bail!("expected type parameter") };
        Ok(plain(t)?.to_string())
    };
    Ok((arg(0)?, arg(1)?))
}

fn parameters(g: &Generics) -> Result<(&syn::TypeParam, &syn::TypeParam)> {
    ensure!(g.params.len() == 2, "expected two parameters on a cycle member");
    let mut p = g.type_params();
    let a = p.next().context("missing inner type")?;
    let b = p.next().context("missing storage type")?;
    ensure!(
        a.attrs.is_empty()
            && b.attrs.is_empty()
            && a.bounds.is_empty()
            && b.bounds.is_empty()
            && a.default.is_none()
            && a.ident != b.ident,
        "unexpected record parameter bounds"
    );
    if let Some(d) = &b.default {
        plain(d)?;
    }
    Ok((a, b))
}

pub(super) fn extend(
    text: &str,
    out: &mut Changes,
    decl: &syn::Ident,
    g: &Generics,
    owner: &syn::Ident,
    is_record: bool,
) -> Result<(String, String)> {
    let (t, s) = parameters(g)?;
    let (x, y) = (t.ident.to_string(), s.ident.to_string());
    ensure!(is_record || s.default.is_none(), "defaulted impl");
    let clause = g.where_clause.as_ref().context("missing record constraints")?;
    let mut n = 0;
    for p in &clause.predicates {
        let WherePredicate::Type(b) = p else { bail!("unrecognized record predicate") };
        if plain(&b.bounded_ty)? != &s.ident {
            continue;
        }
        let bound = b.bounds.first().context("missing storage bound")?;
        let TypeParamBound::Trait(tr) = bound else { bail!("not a trait constraint") };
        let args = arguments(&tr.path)?;
        ensure!(
            b.bounds.len() == 1
                && tr.path.segments[0].ident == *owner
                && tr.lifetimes.is_none()
                && tr.paren_token.is_none()
                && matches!(tr.modifier, syn::TraitBoundModifier::None)
                && args.args.len() == 1
                && matches!(&args.args[0],syn::GenericArgument::Type(t) if plain(t).is_ok_and(|p|p==&x)),
            "unrecognized storage constraint"
        );
        out.put(text, &tr.path, format!("{PREFIX}Evidence<{x},{TAG}>"))?;
        n += 1;
    }
    ensure!(n == 1, "missing or ambiguous storage constraint");
    let angle = g.lt_token.context("missing record parameters")?.span.byte_range().start;
    let end = g.gt_token.context("missing record parameters")?.span.byte_range().end;
    if is_record {
        out.put(text, decl, format!("{PREFIX}{decl}"))?;
    }
    out.add(angle..end, format!("<{x},{y},{TAG}>"))?;
    Ok((x, y))
}

pub(super) fn slot<'a>(bound: &'a syn::TraitItemType, name: &syn::Ident, p: &syn::Ident) -> Result<&'a Type> {
    let Some(TypeParamBound::Trait(tr)) = bound.bounds.first() else { bail!("missing stack bound") };
    let args = arguments(&tr.path)?;
    let Some(syn::GenericArgument::AssocType(eq)) = args.args.first() else {
        bail!("stack bound has no element equality")
    };
    ensure!(
        bound.bounds.len() == 1
            && args.args.len() == 1
            && eq.generics.is_none()
            && pair(&eq.ty, name)? == (p.to_string(), "Self".into()),
        "recursive stack must contain the exact record"
    );
    Ok(&eq.ty)
}

pub(super) fn projection<'a>(t: &'a Type, s: &str, data: &syn::Ident) -> Result<&'a Type> {
    let Type::Path(path) = t else { bail!("expected projection container") };
    let a = arguments(&path.path)?;
    let Some(syn::GenericArgument::Type(t @ Type::Path(projected))) = a.args.first() else {
        bail!("missing projection")
    };
    let p = &projected.path;
    ensure!(
        a.args.len() == 1
            && projected.qself.is_none()
            && p.leading_colon.is_none()
            && p.segments.len() == 2
            && p.segments[0].ident == s
            && p.segments[1].ident == *data
            && p.segments.iter().all(|s| s.arguments.is_empty()),
        "not the selected projection"
    );
    Ok(t)
}

pub(super) fn eq_derives(attrs: &[syn::Attribute]) -> Result<()> {
    let mut derives = BTreeSet::new();
    for a in attrs {
        if a.path().is_ident("doc") {
            continue;
        }
        ensure!(a.path().is_ident("derive"), "unexpected record attribute");
        let names = a.parse_args_with(syn::punctuated::Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated)?;
        for name in names {
            ensure!(
                matches!(name.to_string().as_str(), "Eq" | "PartialEq") && derives.insert(name.to_string()),
                "only equality derives can be forwarded through a marker"
            );
        }
    }
    Ok(())
}

pub(super) fn implementation_type<'a>(f: &'a syn::Type, n: &syn::Ident) -> Result<&'a Type> {
    match f {
        Type::Array(arr) => Ok(&arr.elem),
        Type::Path(p) if p.qself.is_none() && !p.path.segments.iter().any(|s| s.ident == *n) => {
            let args = arguments(&p.path)?;
            ensure!(args.args.len() == 1, "ambiguous storage owner");
            let syn::GenericArgument::Type(Type::Array(a)) = &args.args[0] else { bail!("expected a stored array") };
            Ok(&a.elem)
        }
        _ => bail!("expected an array or a single owner of an array"),
    }
}
