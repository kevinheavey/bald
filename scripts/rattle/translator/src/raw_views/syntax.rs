//! The dynamic form must implement the same operations as the thin
//! wrappers. Match complete bodies, including how the pointer is obtained.
//! The original methods remain in the crate for all sized instantiations.
use super::evidence::{Evidence, Wrapper};
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;
use syn::{
    Expr, FnArg, GenericParam, ImplItem, ImplItemFn, Item, ItemImpl, ItemStruct, Member, Pat, Stmt, Type,
    spanned::Spanned,
};

#[derive(Debug)]
pub(super) struct Borrow {
    pub name: String,
    pub signature: String,
    pub original: String,
    pub lifetime: String,
    pub parameter: String,
    pub proof: String,
}

pub(super) struct Shape {
    pub declaration: String,
    pub pointer: String,
    pub convert: String,
    pub read: Borrow,
    pub write: Borrow,
    pub sized: BTreeMap<usize, String>,
}

fn text<'a>(source: &'a str, node: &impl Spanned) -> &'a str {
    &source[node.span().byte_range()]
}

fn identifier(name: &str) -> Result<&str> {
    ensure!(
        name.is_ascii() && syn::parse_str::<syn::Ident>(name).is_ok() && !name.starts_with("r#"),
        "unsupported identifier in raw view {name}"
    );
    Ok(name)
}

fn tokens(text: &str) -> Result<String> {
    Ok(text.parse::<proc_macro2::TokenStream>().map_err(|_| anyhow::anyhow!("invalid pointer tokens"))?.to_string())
}

fn expect(source: &str, node: &impl Spanned, pattern: &str, why: &str) -> Result<()> {
    ensure!(tokens(text(source, node))? == tokens(pattern)?, "{why} near byte {}", node.span().byte_range().start);
    Ok(())
}

struct Params {
    lifetime: String,
    ty: String,
}

fn params(g: &syn::Generics, src: &str) -> Result<Params> {
    let mut params = g.params.iter();
    let (Some(GenericParam::Lifetime(l)), Some(GenericParam::Type(t)), None) =
        (params.next(), params.next(), params.next())
    else {
        bail!("expected a lifetime and a pointee parameter")
    };
    let lifetime = identifier(&l.lifetime.ident.to_string())?.to_owned();
    let ty = identifier(&t.ident.to_string())?.to_owned();
    ensure!(
        l.attrs.is_empty() && l.bounds.is_empty() && t.attrs.is_empty() && t.default.is_none(),
        "conditional or bounded pointer parameter"
    );
    if let Some(clause) = &g.where_clause {
        ensure!(clause.predicates.len() == 1 && t.bounds.is_empty(), "additional pointer bounds");
        expect(src, clause.predicates.first().unwrap(), &format!("{ty}: ?Sized"), "expected ?Sized")?;
    } else {
        expect(src, t, &format!("{ty}: ?Sized"), "expected ?Sized")?;
    }
    Ok(Params { lifetime, ty })
}

struct Definition<'a> {
    item: &'a ItemStruct,
    name: String,
    pointer: String,
    phantom: String,
    methods: BTreeMap<usize, (&'a ImplItemFn, Params)>,
}

fn definition<'a>(file: &'a syn::File, src: &str, info: &Wrapper) -> Result<Definition<'a>> {
    let item = file
        .items
        .iter()
        .find_map(|item| match item {
            Item::Struct(s) if s.ident.span().byte_range().start == info.declaration => Some(s),
            _ => None,
        })
        .context("pointer wrapper must be a direct module item")?;
    let name = identifier(&item.ident.to_string())?.to_owned();
    for part in info.path.split("::").skip(1) {
        identifier(part)?;
    }
    ensure!(info.path.ends_with(&format!("::{name}")), "pointer definition path mismatch");
    params(&item.generics, src)?;
    let mut repr = 0;
    for attr in &item.attrs {
        if attr.path().is_ident("doc") {
            continue;
        }
        expect(src, attr, "#[repr(transparent)]", "unexpected raw pointer attribute")?;
        repr += 1;
    }
    ensure!(repr == 1 && item.fields.len() == 2, "unexpected raw pointer layout");
    let field = |index: usize, site: usize| -> Result<String> {
        let f = item.fields.iter().nth(index).unwrap();
        let id = f.ident.as_ref().context("unnamed pointer fields")?;
        ensure!(
            id.span().byte_range().start == site && f.attrs.iter().all(|a| a.path().is_ident("doc")),
            "conditional or mismatched pointer field"
        );
        Ok(identifier(&id.to_string())?.to_owned())
    };
    let pointer = field(0, info.pointer)?;
    let phantom = field(1, info.marker)?;
    let mut methods = BTreeMap::new();
    let mut copy = false;
    let mut clone = false;
    for it in &file.items {
        let Item::Impl(block) = it else { continue };
        let Type::Path(ty) = &*block.self_ty else { continue };
        if ty.qself.is_some() || ty.path.segments.len() != 1 || ty.path.segments[0].ident != name {
            continue;
        }
        let offset = block.impl_token.span.byte_range().start;
        if offset == info.copy || offset == info.clone {
            let p = params(&block.generics, src)?;
            check_impl(src, block, &p, &name)?;
            if offset == info.copy {
                ensure!(block.items.is_empty(), "custom Copy impl");
                copy = true;
            } else {
                let [ImplItem::Fn(f)] = block.items.as_slice() else { bail!("unexpected Clone methods") };
                expect(src, &f.sig, "fn clone(&self) -> Self", "expected Clone signature")?;
                expect(src, &f.block, "{ *self }", "custom Clone behavior")?;
                clone = true;
            }
        } else if block.trait_.is_none() {
            for entry in &block.items {
                if let ImplItem::Fn(m) = entry {
                    let loc = m.sig.ident.span().byte_range().start;
                    ensure!(methods.insert(loc, (m, block)).is_none(), "repeated pointer method");
                }
            }
        }
    }
    ensure!(copy && clone, "cannot locate pointer Copy and Clone implementations");
    let methods = methods
        .into_iter()
        .filter_map(|(at, (m, block))| {
            // The same type can also have methods available only on sized pointees.
            let p = params(&block.generics, src).ok()?;
            Some(check_impl(src, block, &p, &name).map(|_| (at, (m, p))))
        })
        .collect::<Result<_>>()?;
    Ok(Definition { item, name, pointer, phantom, methods })
}

fn check_impl(src: &str, block: &ItemImpl, p: &Params, name: &str) -> Result<()> {
    ensure!(
        block.attrs.iter().all(|a| a.path().is_ident("doc")) && block.unsafety.is_none(),
        "conditional or unsafe pointer implementation"
    );
    expect(src, &block.self_ty, &format!("{name}<'{},{}>", p.lifetime, p.ty), "pointer type parameters changed")
}

impl Definition<'_> {
    fn method(&self, at: usize) -> Result<(&ImplItemFn, &Params)> {
        let (m, p) = self.methods.get(&at).context("expected inherent pointer method on a ?Sized pointee")?;
        ensure!(
            m.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
                && m.sig.generics.params.is_empty()
                && m.sig.generics.where_clause.is_none()
                && m.sig.abi.is_none()
                && m.sig.constness.is_none()
                && m.sig.asyncness.is_none()
                && m.sig.variadic.is_none(),
            "unsupported pointer method qualifiers"
        );
        identifier(&m.sig.ident.to_string())?;
        Ok((m, p))
    }

    fn borrow(&self, src: &str, proof: &Evidence, info: &Wrapper, mutable: bool) -> Result<Borrow> {
        let (m, p) = self.method(info.read)?;
        ensure!(matches!(m.vis, syn::Visibility::Public(_)), "expected public method on private wrapper");
        let name = m.sig.ident.to_string();
        let qualifier = if mutable { "mut " } else { "" };
        expect(
            src,
            &m.sig,
            &format!("unsafe fn {name}(self) -> &'{} {qualifier}{}", p.lifetime, p.ty),
            "pointer dereference signature",
        )?;
        expect(
            src,
            &m.block,
            &format!("{{ unsafe {{ &{qualifier}*self.{}.as_ptr() }} }}", self.pointer),
            "pointer dereference must only expose its stored address",
        )?;
        let call = proof.expose.get(&info.read).context("expected core NonNull::as_ptr")?;
        ensure!(m.block.span().byte_range().contains(call), "pointer resolution outside method");
        let mut prefix = info.path.strip_prefix("crate::").unwrap().split("::").collect::<Vec<_>>();
        prefix.pop();
        prefix.push("impl");
        let label = format!("{}-{}-{}-{}-{name}", prefix.join("-"), self.name, p.lifetime, p.ty);
        let start = m.vis.span().byte_range().start;
        Ok(Borrow {
            name,
            signature: src[start..m.sig.span().byte_range().end].to_owned(),
            original: src[start..m.block.span().byte_range().end].to_owned(),
            lifetime: p.lifetime.clone(),
            parameter: p.ty.clone(),
            proof: label,
        })
    }

    fn record<'a>(&self, func: &'a ImplItemFn) -> Result<&'a Expr> {
        let [Stmt::Expr(Expr::Struct(s), None)] = func.block.stmts.as_slice() else {
            bail!("pointer construction must be a single struct literal")
        };
        ensure!(
            s.attrs.is_empty()
                && s.qself.is_none()
                && s.rest.is_none()
                && (s.path.is_ident(self.name.as_str()) || s.path.is_ident("Self"))
                && s.fields.len() == 2,
            "unexpected pointer construction"
        );
        let mut pointer = None;
        let mut marker = false;
        for field in &s.fields {
            ensure!(field.attrs.is_empty(), "conditional pointer field");
            let Member::Named(id) = &field.member else { bail!("missing named pointer field") };
            if *id == self.pointer {
                pointer = Some(&field.expr);
            } else if *id == self.phantom
                && let Expr::Path(path) = &field.expr
                && path.attrs.is_empty()
                && path.path.segments.last().is_some_and(|seg| seg.ident == "PhantomData")
            {
                marker = true;
            }
        }
        ensure!(marker, "expected plain PhantomData");
        pointer.context("missing pointer in constructor")
    }
}

fn argument(f: &ImplItemFn) -> Result<String> {
    let Some(FnArg::Typed(arg)) = f.sig.inputs.first() else { bail!("expected pointer argument") };
    let Pat::Ident(p) = &*arg.pat else { bail!("expected named pointer argument") };
    Ok(identifier(&p.ident.to_string())?.to_owned())
}

pub(super) fn inspect(src: &str, evidence: &Evidence) -> Result<Shape> {
    let file = syn::parse_file(src)?;
    let shared = definition(&file, src, &evidence.shared)?;
    let unique = definition(&file, src, &evidence.unique)?;
    let read = shared.borrow(src, evidence, &evidence.shared, false)?;
    let write = unique.borrow(src, evidence, &evidence.unique, true)?;
    let (f, p) = shared.method(evidence.convert)?;
    let convert = f.sig.ident.to_string();
    expect(
        src,
        &f.sig,
        &format!("fn {convert}(self) -> {}<'{},{}>", unique.name, p.lifetime, p.ty),
        "view conversion signature",
    )?;
    expect(src, unique.record(f)?, &format!("self.{}", shared.pointer), "view conversion must preserve the pointer")?;
    let (raw, p) = shared.method(evidence.raw)?;
    let arg = argument(raw)?;
    expect(
        src,
        &raw.sig,
        &format!("fn {}({arg}:NonNull<{}>) -> Self", raw.sig.ident, p.ty),
        "unexpected raw constructor signature",
    )?;
    expect(src, shared.record(raw)?, &arg, "raw constructor must preserve the pointer")?;
    let mut sized = BTreeMap::new();
    for (&at, &site) in &evidence.from {
        if !shared.methods.contains_key(&at) {
            continue;
        }
        ensure!(!evidence.exports.contains(&at), "reachable pointer constructor");
        let (m, p) = shared.method(at)?;
        let arg = argument(m)?;
        expect(
            src,
            &m.sig,
            &format!("fn {}({arg}: &'{} {}) -> Self", m.sig.ident, p.lifetime, p.ty),
            "borrowed pointer constructor signature",
        )?;
        let pointer = shared.record(m)?;
        ensure!(pointer.span().byte_range().start == site, "ambiguous core NonNull::from");
        expect(src, pointer, &format!("NonNull::from({arg})"), "unexpected borrowed pointer")?;
        sized.insert(m.sig.span().byte_range().end, format!(" where {}: ::core::marker::Sized", p.ty));
    }
    Ok(Shape { declaration: text(src, shared.item).to_owned(), pointer: shared.pointer, convert, read, write, sized })
}
