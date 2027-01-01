//! Signature edits are available only for a single named borrow. No
//! extra occurrence of its type parameter may observe the change to a
//! reference type (including explicit type arguments in the body).
use super::{Edit, Input, Parent};
use proc_macro2::{TokenStream, TokenTree};
use std::collections::BTreeMap;
use syn::{
    FnArg, GenericArgument, Generics, ItemImpl, PathArguments, Signature, Type, TypeParamBound, spanned::Spanned,
    visit::Visit,
};

type Header<'a> = (&'a Signature, Option<&'a ItemImpl>, &'a syn::Block);

#[derive(Default)]
pub(super) struct Headers<'a> {
    entries: BTreeMap<usize, Option<Header<'a>>>,
}
impl<'a> Visit<'a> for Headers<'a> {
    fn visit_item_fn(&mut self, item: &'a syn::ItemFn) {
        self.remember(&item.sig, None, &item.block);
    }
    fn visit_item_trait(&mut self, item: &'a syn::ItemTrait) {
        for member in &item.items {
            if let syn::TraitItem::Fn(method) = member
                && let Some(body) = &method.default
            {
                self.remember(&method.sig, None, body);
            }
        }
    }
    fn visit_item_impl(&mut self, item: &'a ItemImpl) {
        for member in &item.items {
            if let syn::ImplItem::Fn(method) = member {
                let parent = item.trait_.as_ref().map(|_| item);
                self.remember(&method.sig, parent, &method.block);
            }
        }
    }
}

fn uses(tree: TokenStream, name: &syn::Ident) -> usize {
    tree.into_iter()
        .map(|t| match t {
            TokenTree::Group(group) => uses(group.stream(), name),
            TokenTree::Ident(id) if id == *name => 1,
            _ => 0,
        })
        .sum()
}

fn reference(ty: &Type, mutable: bool) -> Option<(Option<&syn::Lifetime>, &syn::Ident)> {
    let Type::Reference(t) = ty else { return None };
    let Type::Path(p) = t.elem.as_ref() else { return None };
    if t.mutability.is_some() != mutable
        || p.qself.is_some()
        || t.lifetime.as_ref().is_some_and(|l| l.ident == "static")
    {
        return None;
    }
    Some((t.lifetime.as_ref().filter(|l| l.ident != "_"), p.path.get_ident()?))
}

// An argument that becomes a value no longer gives Rust a reference to
// which it can tie an elided output. Name that one lifetime on both sides.
fn elided(text: &str, sig: &Signature, mutable: bool, edits: &mut Vec<Edit>) -> Option<syn::Lifetime> {
    const NAME: &str = "'__bald_input";
    if text.contains(NAME) {
        return None;
    }
    // With a borrowed receiver, all elided output lifetimes belong to
    // self. A separate lifetime for the needle changes no return type.
    if !mutable && sig.receiver().is_some_and(|r| r.reference.is_some() && r.colon_token.is_none()) {
        let position = sig.generics.lt_token?.span.byte_range().end;
        edits.push((position..position, format!("{NAME}, ")));
        return Some(syn::Lifetime::new(NAME, sig.ident.span()));
    }
    if sig.inputs.len() != 1 || sig.generics.params.len() != 1 {
        return None;
    }
    let syn::ReturnType::Type(_, result) = &sig.output else { return None };
    let position = sig.generics.lt_token?.span.byte_range().end;
    edits.push((position..position, format!("{NAME}, ")));
    match result.as_ref() {
        Type::Reference(r) if r.mutability.is_some() == mutable && r.lifetime.is_none() => {
            let at = r.and_token.span.byte_range().end;
            edits.push((at..at, format!("{NAME} ")));
        }
        Type::Path(p) if p.qself.is_none() => {
            let PathArguments::AngleBracketed(a) = &p.path.segments.last()?.arguments else { return None };
            let GenericArgument::Lifetime(life) = a.args.first()? else { return None };
            if a.args.len() != 1 || life.ident != "_" {
                return None;
            }
            edits.push((life.span().byte_range(), NAME.into()));
        }
        _ => return None,
    }
    Some(syn::Lifetime::new(NAME, sig.ident.span()))
}

// Only consume the mutable borrow in the return expression. A single
// syntactic occurrence inside a loop could perform many conversions.
fn single_view(body: &syn::Block, fact: &Input) -> bool {
    let [syn::Stmt::Expr(expr, None)] = &body.stmts[..] else { return false };
    let expr = match expr {
        syn::Expr::Call(c) if c.args.len() == 1 && matches!(&*c.func, syn::Expr::Path(_)) => &c.args[0],
        e => e,
    };
    let syn::Expr::MethodCall(call) = expr else { return false };
    fact.views.len() == 1 && fact.views.iter().any(|(_, pos)| call.method.span().byte_range().start == *pos)
}

fn bound(generics: &Generics, name: &syn::Ident, life: Option<&syn::Lifetime>, mutable: bool) -> Option<Edit> {
    let param = generics.type_params().find(|p| p.ident == *name)?;
    if param.default.is_some() || !param.attrs.is_empty() || generics.where_clause.is_some() {
        return None;
    }
    let mut sized = false;
    let mut view = false;
    let mut outlives = false;
    for item in &param.bounds {
        match item {
            TypeParamBound::Lifetime(a) if Some(a) == life && !outlives => outlives = true,
            TypeParamBound::Trait(b) if b.lifetimes.is_none() && b.paren_token.is_none() => {
                if matches!(b.modifier, syn::TraitBoundModifier::Maybe(_)) && b.path.is_ident("Sized") && !sized {
                    sized = true;
                } else if let Some(last) = b.path.segments.last()
                    && matches!(b.modifier, syn::TraitBoundModifier::None)
                    && last.ident == if mutable { "AsMut" } else { "AsRef" }
                    && !view
                    && let PathArguments::AngleBracketed(a) = &last.arguments
                    && a.args.len() == 1
                    && let GenericArgument::Type(Type::Slice(s)) = a.args.first()?
                    && matches!(&*s.elem,Type::Path(t) if t.qself.is_none() && t.path.is_ident("u8"))
                {
                    view = true;
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    if !sized || !view {
        return None;
    }
    let start = param.bounds.first()?.span().byte_range().start;
    let end = param.bounds.last()?.span().byte_range().end;
    let Some(life) = life else {
        return (!mutable).then(|| (start..end, "crate::__bald_views::Key".into()));
    };
    let suffix = if outlives { format!(" + {life}") } else { String::new() };
    let kind = if mutable { "BytesMut" } else { "Bytes" };
    Some((start..end, format!("crate::__bald_views::{kind}<{life}>{suffix}")))
}

impl<'a> Headers<'a> {
    fn remember(&mut self, sig: &'a Signature, parent: Option<&'a ItemImpl>, body: &'a syn::Block) {
        if sig.abi.is_some()
            || sig.constness.is_some()
            || sig.asyncness.is_some()
            || sig.variadic.is_some()
            || sig.unsafety.is_some()
        {
            return;
        }
        let key = sig.ident.span().byte_range().start;
        self.entries.entry(key).and_modify(|x| *x = None).or_insert(Some((sig, parent, body)));
    }

    pub(super) fn edits(&self, text: &str, def: usize, fact: &Input, key: bool) -> Option<Vec<Edit>> {
        let occurrences = |span: proc_macro2::Span, name: &syn::Ident| -> Option<usize> {
            Some(uses(text.get(span.byte_range())?.parse().ok()?, name))
        };
        let (sig, parent, body) = (*self.entries.get(&def)?)?;
        let FnArg::Typed(arg) = sig.inputs.iter().nth(fact.index)? else { return None };
        let (declared, name) = reference(&arg.ty, fact.mutable)?;
        let mut edits = vec![(arg.ty.span().byte_range(), name.to_string())];
        if fact.parent.is_some() != parent.is_some() || (fact.mutable && !single_view(body, fact)) {
            return None;
        }
        let explicit;
        let life = match declared {
            // Neither a named key lifetime nor an output elided to
            // anything except &self may flow through the short loan.
            None if key
                && !fact.mutable
                && sig
                    .receiver()
                    .is_some_and(|r| r.reference.is_some() && r.colon_token.is_none() && r.mutability.is_none()) =>
            {
                None
            }
            _ if key => return None,
            Some(life) => Some(life),
            None if parent.is_none() => {
                explicit = elided(text, sig, fact.mutable, &mut edits)?;
                Some(&explicit)
            }
            None => return None,
        };
        let generics = if let Some(item) = parent {
            let trait_name = match fact.parent? {
                Parent::From if item.items.len() == 1 && sig.ident == "from" => "From",
                Parent::Index
                    if item.items.len() == 2
                        && sig.ident == "index"
                        && item.items.iter().any(|m| matches!(m,syn::ImplItem::Type(t) if t.ident=="Output"))
                        && sig.receiver().is_some_and(|r| r.reference.is_some() && r.mutability.is_none()) =>
                {
                    "Index"
                }
                _ => return None,
            };
            if item.unsafety.is_some() || occurrences(item.span(), name)? != 3 {
                return None;
            }
            let (negative, path, _) = item.trait_.as_ref()?;
            let last = path.segments.last()?;
            let PathArguments::AngleBracketed(args) = &last.arguments else { return None };
            let GenericArgument::Type(ty) = args.args.first()? else { return None };
            if negative.is_some()
                || last.ident != trait_name
                || args.args.len() != 1
                || reference(ty, false)? != (declared, name)
            {
                return None;
            }
            edits.push((ty.span().byte_range(), name.to_string()));
            &item.generics
        } else {
            // Type and value identifiers live in distinct namespaces.
            let uses = 2 + usize::from(sig.ident == *name);
            if occurrences(sig.span(), name)? != uses || occurrences(body.span(), name)? != 0 {
                return None;
            }
            &sig.generics
        };
        edits.push(bound(generics, name, life, fact.mutable)?);
        Some(edits)
    }
}
