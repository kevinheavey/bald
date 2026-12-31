//! Adapt the standard SliceIndex bound at the Rattle boundary. In Rust,
//! get borrows the input and output of the trait. In Rattle the same
//! lifetime is part of the trait arguments themselves.
#[cfg(test)]
mod tests;

use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{
    FnArg, GenericArgument, Generics, ImplItem, ItemImpl, Lifetime, PathArguments, Signature, Type, TypeParamBound,
    WherePredicate, spanned::Spanned, visit::Visit,
};

type Positions = BTreeSet<(usize, usize)>;
type Inventory = BTreeMap<PathBuf, Positions>;

fn inventory(src: &Path, facts: &str) -> Result<Inventory> {
    let mut inventory = Inventory::new();
    for line in facts.lines().filter(|s| s.starts_with("slice_index\t")) {
        let words = line.split('\t').collect::<Vec<_>>();
        let [_, start, end] = words.as_slice() else { bail!("invalid slice index record") };
        let (file, lo) = at(src, start).context("expanded slice index")?;
        let (other, hi) = at(src, end)?;
        ensure!(
            other == file && lo < hi && inventory.entry(file).or_default().insert((lo, hi)),
            "ambiguous slice index reference"
        );
    }
    ensure!(!inventory.is_empty(), "lost resolved SliceIndex bound");
    Ok(inventory)
}

fn sole_lifetime(g: &Generics) -> Option<&Lifetime> {
    let mut iter = g.lifetimes();
    let arg = iter.next()?;
    (arg.bounds.is_empty() && iter.next().is_none()).then_some(&arg.lifetime)
}

fn parameter(t: &Type) -> Option<&syn::Ident> {
    let Type::Path(p) = t else { return None };
    p.path.get_ident().filter(|_| p.qself.is_none())
}

fn witness<'a>(sig: &'a Signature, imp: Option<&'a ItemImpl>, inner: &str, source: &str) -> Option<&'a Lifetime> {
    if sig.asyncness.is_some() || sig.abi.is_some() || sig.unsafety.is_some() {
        return None;
    }
    if let Some(i) = imp {
        // A consuming method on a view with a single lifetime. Require a
        // direct lifetime argument, not a lifetime in an unrelated bound.
        let life = sole_lifetime(&i.generics)?;
        let Type::Path(p) = &*i.self_ty else { return None };
        let PathArguments::AngleBracketed(args) = &p.path.segments.last()?.arguments else { return None };
        if i.trait_.is_some()
            || p.qself.is_some()
            || sig.generics.lifetimes().next().is_some()
            || !matches!(args.args.first(),Some(GenericArgument::Lifetime(l)) if l.ident==life.ident)
            || args.args.iter().skip(1).any(|a| !matches!(a,GenericArgument::Type(t) if parameter(t).is_some()))
            || !sig.receiver().is_some_and(|r| r.reference.is_none() && r.colon_token.is_none())
        {
            return None;
        }
        return Some(life);
    }
    // A free function with exactly one explicitly named shared slice.
    let life = sole_lifetime(&sig.generics)?;
    let mut found = false;
    for param in &sig.inputs {
        let FnArg::Typed(arg) = param else { return None };
        if let Type::Reference(r) = &*arg.ty {
            if found
                || r.mutability.is_some()
                || r.lifetime.as_ref()?.ident != life.ident
                || source.get(r.elem.span().byte_range())? != inner
            {
                return None;
            }
            found = true;
        }
    }
    found.then_some(life)
}

struct Bounds<'a> {
    text: &'a str,
    expected: &'a Positions,
    found: Positions,
    insertions: BTreeMap<usize, String>,
}

impl Bounds<'_> {
    fn method(&mut self, sig: &Signature, imp: Option<&ItemImpl>) {
        let Some(clause) = &sig.generics.where_clause else { return };
        for pred in &clause.predicates {
            let WherePredicate::Type(p) = pred else { continue };
            let Some(ty) = parameter(&p.bounded_ty) else { continue };
            if p.lifetimes.is_some()
                || !sig.generics.type_params().any(|p| p.ident == *ty)
                || sig.inputs.iter().filter(|a| matches!(a,FnArg::Typed(t) if parameter(&t.ty)==Some(ty))).count() != 1
            {
                continue;
            }
            for bound in &p.bounds {
                let TypeParamBound::Trait(b) = bound else { continue };
                let pos = b.path.span().byte_range();
                let key = (pos.start, pos.end);
                if !self.expected.contains(&key)
                    || b.lifetimes.is_some()
                    || b.paren_token.is_some()
                    || !matches!(b.modifier, syn::TraitBoundModifier::None)
                {
                    continue;
                }
                let Some(segment) = b.path.segments.last() else { continue };
                let PathArguments::AngleBracketed(args) = &segment.arguments else { continue };
                let list = args.args.iter().collect::<Vec<_>>();
                let [GenericArgument::Type(Type::Slice(input)), GenericArgument::AssocType(out)] = list.as_slice()
                else {
                    continue;
                };
                if out.ident != "Output" || out.generics.is_some() || !matches!(out.ty, Type::Slice(_)) {
                    continue;
                }
                let a = input.span().byte_range();
                let z = out.ty.span().byte_range();
                let Some(element) = self.text.get(a.clone()) else { continue };
                if self.text.get(z.clone()) != Some(element) {
                    continue;
                }
                let Some(life) = witness(sig, imp, element, self.text) else { continue };
                let prefix = format!("&{life} ");
                self.insertions.insert(a.start, prefix.clone());
                self.insertions.insert(z.start, prefix);
                self.found.insert(key);
            }
        }
    }
}

impl<'a> Visit<'a> for Bounds<'_> {
    fn visit_item_impl(&mut self, i: &'a ItemImpl) {
        for item in &i.items {
            if let ImplItem::Fn(f) = item {
                self.method(&f.sig, Some(i));
            }
        }
    }
    fn visit_item_fn(&mut self, item: &'a syn::ItemFn) {
        self.method(&item.sig, None);
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let regular = inventory(src, &r.discover_mode(id, p, src, false)?)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, true))?;
    let tests = inventory(src, &other.context("slice bounds require a complete test graph")?)?;
    ensure!(regular == tests, "SliceIndex bounds vary under cfg(test)");
    let mut files = vec![];
    let mut rendered_files = vec![];
    for (file, positions) in regular {
        let original = fs::read_to_string(&file)?;
        let mut changes =
            Bounds { text: &original, expected: &positions, found: Positions::new(), insertions: BTreeMap::new() };
        changes.visit_file(&syn::parse_file(&original)?);
        ensure!(
            changes.found == positions && changes.insertions.len() == 2 * positions.len(),
            "unsupported SliceIndex bound or ambiguous input lifetime in {}",
            file.strip_prefix(src)?.display()
        );
        let mut rendered = original.clone();
        for (at, prefix) in changes.insertions.iter().rev() {
            rendered.insert_str(*at, prefix);
        }
        syn::parse_file(&rendered)?;
        files.push(json!({"file":file.strip_prefix(src)?,"before":digest_bytes(original.as_bytes()),
                          "after":digest_bytes(rendered.as_bytes()),"prefixes":changes.insertions}));
        rendered_files.push((file, rendered));
    }
    // Diagnose an unsupported public bound before asking whether
    // otherwise valid insertions could shift any observed locations.
    crate::script::check_locations(src)?;
    for (file, rendered) in rendered_files {
        fs::write(file, rendered)?;
    }
    Ok(json!({"rule":"borrowed slice index","classification":"experimental","files":files,
        "verification":"Rust resolved core SliceIndex in both modes. The target spelling requires a Rattle check.",
        "limit":"Shared subslices using an existing named lifetime. Only ranges supported by the Rattle standard library."}))
}
