//! A private AsRef adapter called exclusively as f::<[u8]> already
//! receives a slice. Making that explicit avoids an additional temporary
//! reference to the slice in the Rust compatibility dialect.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

type Site = (PathBuf, usize);
type Inventory = BTreeMap<Site, BTreeSet<(String, Site, Site, String)>>;

fn inventory(src: &Path, rows: &str, concrete: bool) -> Result<Inventory> {
    let mut entries = Inventory::new();
    let key = if concrete { "slice_adapter_concrete\t" } else { "slice_adapter\t" };
    for data in rows.lines().filter_map(|line| line.strip_prefix(key)) {
        let fields = data.split('\t').collect::<Vec<_>>();
        let [def, id, view, call, result] = fields.as_slice() else { bail!("bad byte view record") };
        let site = at(src, def)?;
        let fact = (id.to_string(), at(src, view)?, at(src, call)?, result.to_string());
        ensure!(entries.entry(site).or_default().insert(fact), "shared byte view call");
    }
    Ok(entries)
}

struct ExtraUse<'a>(&'a syn::Ident, bool);
impl<'a> Visit<'a> for ExtraUse<'_> {
    fn visit_ident(&mut self, ident: &'a syn::Ident) {
        self.1 |= self.0 == ident;
    }
    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.1 = true;
    }
    fn visit_item(&mut self, _: &'a syn::Item) {
        self.1 = true;
    }
}

fn byte_bounds(parameter: &syn::TypeParam) -> bool {
    use syn::{GenericArgument, PathArguments, TraitBoundModifier, Type, TypeParamBound};
    let mut view = false;
    let mut unsized_bound = false;
    for bound in &parameter.bounds {
        let TypeParamBound::Trait(tr) = bound else { return false };
        if tr.lifetimes.is_some() || tr.paren_token.is_some() {
            return false;
        }
        if matches!(tr.modifier, TraitBoundModifier::Maybe(_)) && tr.path.is_ident("Sized") {
            unsized_bound = true;
        } else if matches!(tr.modifier, TraitBoundModifier::None)
            && tr.path.segments.len() == 1
            && tr.path.segments[0].ident == "AsRef"
            && let PathArguments::AngleBracketed(args) = &tr.path.segments[0].arguments
            && args.args.len() == 1
            && let GenericArgument::Type(Type::Slice(bytes)) = &args.args[0]
            && matches!(&*bytes.elem, Type::Path(t) if t.qself.is_none() && t.path.is_ident("u8"))
        {
            view = true;
        }
    }
    view && unsized_bound && parameter.bounds.len() == 2
}

#[derive(Default)]
struct Headers(BTreeMap<usize, (Range<usize>, Range<usize>)>);
impl<'a> Visit<'a> for Headers {
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        let sig = &f.sig;
        let args = &sig.generics;
        if sig.abi.is_some()
            || sig.asyncness.is_some()
            || sig.variadic.is_some()
            || sig.unsafety.is_some()
            || args.params.len() != 1
            || args.where_clause.is_some()
            || sig.inputs.len() != 1
            || f.attrs.iter().any(|a| !a.path().is_ident("doc") && !a.path().is_ident("inline"))
        {
            return;
        }
        let syn::FnArg::Typed(param) = &sig.inputs[0] else { return };
        let syn::Type::Reference(reference) = param.ty.as_ref() else { return };
        let syn::Type::Path(inner) = reference.elem.as_ref() else { return };
        let syn::GenericParam::Type(generic) = &args.params[0] else { return };
        if !byte_bounds(generic)
            || inner.qself.is_some()
            || !inner.path.is_ident(&generic.ident)
            || reference.mutability.is_some()
            || reference.lifetime.is_none()
            || !generic.attrs.is_empty()
            || !param.attrs.is_empty()
            || generic.default.is_some()
            || !matches!(&*param.pat,syn::Pat::Ident(v) if v.by_ref.is_none() && v.subpat.is_none())
        {
            return;
        }
        let mut check = ExtraUse(&generic.ident, false);
        check.visit_return_type(&sig.output);
        check.visit_block(&f.block);
        if !check.1 {
            let generics = args.span().byte_range();
            let ty = inner.span().byte_range();
            self.0.insert(sig.ident.span().byte_range().start, (generics.start..ty.end, generics.end..ty.start));
        }
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    let mut required = inventory(src, rows, false)?;
    let mut edits = BTreeMap::new();
    for (file, def) in required.keys() {
        if edits.contains_key(&(file.clone(), *def)) {
            continue;
        }
        let mut syntax = Headers::default();
        syntax.visit_file(&syn::parse_file(&fs::read_to_string(file)?)?);
        for (start, header) in syntax.0 {
            edits.insert((file.clone(), start), header);
        }
    }
    required.retain(|site, _| edits.contains_key(site));
    if required.is_empty() {
        return Ok(None);
    }
    let other = inventory(src, &r.discover_mode(id, p, src, !p.test)?, false)?;
    ensure!(required.iter().all(|(k, v)| other.get(k) == Some(v)), "private byte view uses differ under cfg(test)");
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let mut sites = vec![];
    for (key, calls) in &required {
        let (file, def) = key;
        let (extent, original) = &edits[key];
        let mut text = fs::read_to_string(file)?;
        let old = text.get(extent.clone()).context("invalid byte view span")?;
        let new = format!("{}[u8]", text.get(original.clone()).context("invalid parameter span")?);
        let width = old.len();
        ensure!(
            old.is_ascii() && !old.contains(['\n', '\r', '\t', '#', '!', '/']) && new.len() <= width,
            "cannot preserve private slice argument coordinates"
        );
        sites.push(json!({"file":file.strip_prefix(src)?,"byte":def,"before":old,"after":new,
            "calls":calls.iter().map(|(_,_,(f,at),ty)| Ok(json!({"file":f.strip_prefix(src)?,"byte":at,"result":ty}))).collect::<Result<Vec<_>>>()?}));
        text.replace_range(extent.clone(), &format!("{new:width$}"));
        fs::write(file, text)?;
    }
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let actual = inventory(src, &rows, true)?;
        ensure!(required.iter().all(|(k, v)| actual.get(k) == Some(v)), "private byte view call or conversion changed");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(Some(json!({"rule":"private byte view","classification":"experimental","fixed_width":true,
        "tracked_references":tracked,"sites":sites,
        "limit":"Only private AsRef adapters with a single use of their parameter. All direct calls in both configurations already select [u8]."})))
}
