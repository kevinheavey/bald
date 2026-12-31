//! A Rust Cow<'a, B> stores a reference to B or a B::Owned. In Rattle
//! the generic form takes the reference and its owner as two type arguments.
//! Only switch forms for a direct delegation on the owned arm. Preserve
//! the Rust version for comparisons, including all earlier translations.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{GenericArgument, Item, ItemImpl, PathArguments, Type, TypeParamBound, WherePredicate, spanned::Spanned};
#[cfg(test)]
mod tests;

#[derive(Debug, Eq, PartialEq)]
struct Delegation {
    trait_path: String,
    subject: String,
    element: String,
    method: String,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Delegation>>;
pub fn candidate(records: &str) -> bool {
    records.lines().any(|row| row.starts_with("cow_owner\t"))
}

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut groups = Plan::new();
    for line in records.lines().filter(|row| row.starts_with("cow_owner\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, site, path, subject, element, method] = fields.as_slice() else { bail!("invalid Cow delegate") };
        let (file, byte) = at(src, site)?;
        let item = Delegation {
            trait_path: path.to_string(),
            subject: subject.to_string(),
            element: element.to_string(),
            method: method.to_string(),
        };
        ensure!(
            groups.entry(file.strip_prefix(src)?.to_path_buf()).or_default().insert(byte, item).is_none(),
            "ambiguous Cow implementation"
        );
    }
    Ok(groups)
}

fn is(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

fn args(path: &syn::Path) -> Result<&syn::AngleBracketedGenericArguments> {
    let PathArguments::AngleBracketed(a) = &path.segments.last().context("empty path")?.arguments else {
        bail!("expected generic arguments")
    };
    Ok(a)
}

// Count only real tokens. Include macro inputs and nested groups in this
// check, as the lifted subject no longer denotes the unsized target.
fn occurrences(tokens: proc_macro2::TokenStream, name: &str) -> usize {
    tokens
        .into_iter()
        .map(|t| match t {
            proc_macro2::TokenTree::Ident(i) => {
                usize::from(i == name || i.to_string().strip_prefix("r#") == Some(name))
            }
            proc_macro2::TokenTree::Group(g) => occurrences(g.stream(), name),
            _ => 0,
        })
        .sum()
}

fn edits(text: &str, i: &ItemImpl, delegate: &Delegation) -> Result<Vec<(Range<usize>, String)>> {
    let subject = &delegate.subject;
    let element = &delegate.element;
    let Some((None, implemented, _)) = &i.trait_ else { bail!("expected a trait implementation") };
    let Type::Path(owner) = &*i.self_ty else { bail!("expected Cow type") };
    let types = args(&owner.path)?;
    let [GenericArgument::Lifetime(lt), GenericArgument::Type(ty)] = types.args.iter().collect::<Vec<_>>()[..] else {
        bail!("expected lifetime and Cow target")
    };
    let g = &i.generics;
    let lifetime = g.lifetimes().next().context("missing Cow lifetime")?;
    ensure!(
        owner.qself.is_none()
            && g.params.len() == 3
            && is(ty, subject)
            && g.lifetimes().count() == 1
            && lifetime.lifetime == *lt
            && lifetime.bounds.is_empty()
            && lifetime.attrs.is_empty()
            && g.type_params().count() == 2
            && g.type_params().all(|v| v.default.is_none() && v.attrs.is_empty() && v.bounds.is_empty())
            && i.unsafety.is_none()
            && i.defaultness.is_none(),
        "unsupported Cow generic parameters"
    );
    let [syn::ImplItem::Fn(method)] = i.items.as_slice() else { bail!("expected a single delegate") };
    ensure!(
        method.sig.ident == delegate.method
            && matches!(method.sig.output,syn::ReturnType::Type(_,ref t) if is(t,"Self")),
        "expected a direct collection returning Self"
    );
    let [syn::Stmt::Expr(syn::Expr::Call(ctor), None)] = method.block.stmts.as_slice() else {
        bail!("expected a direct Cow constructor")
    };
    let Some(syn::Expr::Call(build)) = ctor.args.first() else { bail!("missing owner delegation") };
    let syn::Expr::Path(factory) = &*build.func else { bail!("expected a direct owner method") };
    ensure!(
        factory.qself.is_none()
            && factory.path.leading_colon.is_none()
            && matches!(factory.path.segments.iter().collect::<Vec<_>>().as_slice(),[a,b,c]
        if a.ident==*subject && b.ident=="Owned" && c.ident==delegate.method
        && a.arguments.is_none() && b.arguments.is_none() && c.arguments.is_none()),
        "expected a projection through the borrowed type parameter"
    );
    let first = g.params.pairs().next().context("missing Cow arguments")?;
    let comma = first.punct().context("missing separator")?;
    let life = lifetime.span().byte_range().start..comma.span.byte_range().end;
    let list = types.lt_token.span.byte_range().end..types.gt_token.span.byte_range().start;
    let mut replacements = vec![(life, String::new()), (list, format!("{subject}, {subject}::Owned"))];
    let ident = implemented.segments.last().context("missing trait path")?;
    let clauses = &g.where_clause.as_ref().context("missing owner bound")?.predicates;
    for pred in clauses {
        let WherePredicate::Type(p) = pred else { bail!("unexpected lifetime predicate") };
        if is(&p.bounded_ty, element) {
            continue;
        }
        ensure!(p.lifetimes.is_none() && is(&p.bounded_ty, subject), "unrelated predicate on Cow");
        let [TypeParamBound::Trait(bound), TypeParamBound::Trait(maybe)] = p.bounds.iter().collect::<Vec<_>>()[..]
        else {
            bail!("expected ToOwned and ?Sized")
        };
        ensure!(
            bound.lifetimes.is_none()
                && bound.paren_token.is_none()
                && matches!(bound.modifier, syn::TraitBoundModifier::None)
                && maybe.path.is_ident("Sized")
                && matches!(maybe.modifier, syn::TraitBoundModifier::Maybe(_)),
            "unexpected ownership bounds"
        );
        let a = args(&bound.path)?;
        let Some(GenericArgument::Constraint(c)) = a.args.first() else { bail!("expected a nested owner obligation") };
        let Some(TypeParamBound::Trait(required)) = c.bounds.first() else { bail!("expected a delegated bound") };
        ensure!(
            a.args.len() == 1
                && c.ident == "Owned"
                && c.generics.is_none()
                && c.bounds.len() == 1
                && required.path.segments.last().is_some_and(|s| s.ident == ident.ident)
                && matches!(args(&required.path)?.args.iter().collect::<Vec<_>>().as_slice(),
                [GenericArgument::Type(t)] if is(t,element)),
            "unexpected owned collection bound"
        );
        let r = bound.path.span().byte_range().start..maybe.span().byte_range().end;
        replacements.push((r, format!("::std::borrow::IntoOwned{}", &text[a.span().byte_range()])));
    }
    ensure!(replacements.len() == 3, "missing or duplicate Cow target bound");
    let start = i.impl_token.span.byte_range().start;
    let end = i.brace_token.span.open().byte_range().end;
    let body = method.block.span().byte_range();
    let toks: proc_macro2::TokenStream = text[start..i.brace_token.span.close().byte_range().end]
        .parse()
        .map_err(|_| anyhow::anyhow!("invalid Cow implementation"))?;
    let body_toks = text[body].parse().map_err(|_| anyhow::anyhow!("invalid Cow delegation"))?;
    // One lifetime parameter and one Cow lifetime. Subject in its parameter
    // list, Cow type, where clause and the single B::Owned delegation.
    ensure!(
        occurrences(toks.clone(), subject) == 4 && occurrences(body_toks, subject) == 1,
        "borrowed target used outside its owner projection"
    );
    ensure!(occurrences(toks, &lt.ident.to_string()) == 2, "Cow lifetime escapes into another obligation");
    ensure!(
        !text[start..end].contains(['!', '/', '#'])
            && text[end..].lines().next().is_some_and(|s| s.trim().is_empty())
            && replacements.iter().all(|(at, t)| at.start >= start
                && at.end <= end
                && !t.contains(['\n', '\r'])
                && !text[at.clone()].contains(['\n', '\r'])),
        "Cow rewrite may shift executable tokens or expand a macro"
    );
    Ok(replacements)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let ordinary = plan(src, &r.discover_mode(id, p, src, false)?)?;
    let (test, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, true))?;
    ensure!(
        !ordinary.is_empty() && ordinary == plan(src, &test.context("Cow needs both configurations")?)?,
        "Cow delegation changes under cfg(test)"
    );
    let mut changes = vec![];
    let mut files = vec![];
    for (path, items) in ordinary {
        let file = src.join(&path);
        let mut text = fs::read_to_string(&file)?;
        let parsed = syn::parse_file(&text)?;
        let mut ops = vec![];
        for (start, delegate) in items {
            let item = parsed
                .items
                .iter()
                .find_map(|v| match v {
                    Item::Impl(i) if i.impl_token.span.byte_range().start == start => Some(i),
                    _ => None,
                })
                .context("expected a top-level Cow implementation")?;
            ops.extend(edits(&text, item, &delegate)?);
            changes.push(json!({"file":path,"start":start,"trait":delegate.trait_path,"method":delegate.method,
                "reference":delegate.subject,"item":delegate.element}));
        }
        ops.sort_by_key(|(r, _)| r.start);
        let mut stop = text.len();
        for (range, replacement) in ops.into_iter().rev() {
            ensure!(range.end <= stop, "overlapping Cow declarations");
            stop = range.start;
            text.replace_range(range, &replacement);
        }
        syn::parse_file(&text)?;
        files.push((file, text));
    }
    let reference = src.parent().context("missing staged library")?.join("rust-reference");
    fs::create_dir_all(&reference)?;
    crate::emit::copy(src, &reference.join("src"))?;
    let hash = crate::emit::hash(&reference.join("src"))?;
    for (file, text) in files {
        fs::write(file, text)?;
    }
    Ok(json!({"rule":"generic owned collection","classification":"experimental","sites":changes,
        "rust_reference_sha256":hash,
        "verification":"Both Rust configurations delegate to the same method on ToOwned::Owned. Rattle checks the two-argument Cow type and IntoOwned obligation.",
        "limit":"The target reference must implement IntoOwned. Check client instantiations in Rattle."}))
}
