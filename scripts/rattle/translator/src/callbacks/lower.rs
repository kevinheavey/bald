//! Change only the representation of the table. Keep each callback in its
//! original lexical scope, so that generic parameters, imports, and function
//! item resolution can be checked by the same compiler as the input.
use super::{evidence::File, signature::Slot};
use anyhow::{Context, Result, bail, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};
use syn::{
    Expr, Item, Member, Signature, Type,
    spanned::Spanned,
    visit::{self, Visit},
};

#[derive(Default)]
pub(super) struct Edit {
    range: Range<usize>,
    // Type check the delegates with Rust's own borrowed dyn before emitting
    // the native Rattle handle. This spelling is never run or published.
    rust: String,
    native: Option<String>,
    targets: Vec<(usize, String)>,
    methods: Vec<(usize, String)>,
    read: Option<(usize, String)>,
}

pub(super) struct Checked {
    pub source: String,
    pub replacements: Vec<(String, String)>,
    pub targets: Vec<(usize, String)>,
    pub reads: Vec<(usize, usize)>,
}

pub(super) fn rewrite(source: &str, mut edits: Vec<Edit>) -> Result<Checked> {
    edits.sort_by_key(|e| e.range.start);
    let mut text = String::new();
    let mut last = 0;
    let mut replacements = vec![];
    let mut targets = vec![];
    let mut methods = BTreeMap::new();
    let mut calls = vec![];
    for e in edits {
        text.push_str(source.get(last..e.range.start).context("overlapping table expressions")?);
        last = e.range.end;
        let offset = text.len();
        for (at, signature) in e.targets {
            targets.push((offset + at, signature))
        }
        for (at, slot) in e.methods {
            ensure!(methods.insert(slot, offset + at).is_none(), "duplicate callback slot")
        }
        if let Some((at, slot)) = e.read {
            calls.push((offset + at, slot))
        }
        text.push_str(&e.rust);
        if let Some(native) = e.native {
            replacements.push((e.rust, native))
        }
    }
    text.push_str(source.get(last..).context("invalid table span")?);
    let reads = calls
        .into_iter()
        .map(|(at, slot)| Ok((at, *methods.get(&slot).context("missing callback method")?)))
        .collect::<Result<_>>()?;
    Ok(Checked { source: text, replacements, targets, reads })
}

struct Table<'a> {
    name: String,
    api: String,
    source: &'a str,
    file: &'a File,
    slots: Vec<Slot>,
}

fn tag(name: &str, slot: &str) -> String {
    format!("{name}::{slot}")
}

impl Table<'_> {
    fn definition(&self, range: Range<usize>) -> Edit {
        let Self { name, api, slots, .. } = self;
        let mut methods = vec![];
        let mut common = format!("trait {api} {{\n");
        let mut validation = String::new();
        for slot in slots {
            let prefix = if slot.unsafe_call { "unsafe fn " } else { "fn " };
            methods.push((common.len() + 4 + prefix.len(), tag(name, &slot.name)));
            common.push_str(&format!("    {};\n", slot.method));
            validation.push_str(&slot.validation);
        }
        common.push_str("}\n");
        let bounds = format!("dyn {api} + ::core::marker::Send + ::core::marker::Sync + 'static");
        let rust = format!(
            "{common}{validation}#[derive(Copy,Clone)]\nstruct {name}(&'static ({bounds}));\nimpl {name} {{ fn methods(self) -> &'static ({bounds}) {{ self.0 }} }}"
        );
        let native = format!("{common}type {name} = crate::__rattle_callback::Pick<{bounds}>;");
        Edit { range, rust, native: Some(native), methods, ..Edit::default() }
    }

    fn binding(&self, sig: &Signature, address: &syn::ExprReference, body: &syn::ExprStruct, i: usize) -> Result<Edit> {
        let Self { name, api, source, file, slots, .. } = self;
        ensure!(
            address.mutability.is_none()
                && address.attrs.is_empty()
                && body.attrs.is_empty()
                && body.qself.is_none()
                && body.path.is_ident(name.as_str())
                && body.rest.is_none(),
            "expected &{name} {{ ... }}"
        );
        ensure!(
            sig.constness.is_none() && sig.asyncness.is_none() && sig.abi.is_none(),
            "unsupported callback constructor"
        );
        let generics = &sig.generics;
        let mut parameters = Vec::new();
        for param in &generics.params {
            let syn::GenericParam::Type(t) = param else { bail!("callback constructor needs only type parameters") };
            ensure!(t.attrs.is_empty() && t.default.is_none(), "conditional or default callback type parameter");
            parameters.push(t.ident.to_string());
        }
        let (decl, args, marker) = if parameters.is_empty() {
            (String::new(), String::new(), String::new())
        } else {
            let start = generics.lt_token.as_ref().unwrap().span.byte_range().start;
            let end = generics.gt_token.as_ref().unwrap().span.byte_range().end;
            let params = parameters.join(", ");
            (
                source[start..end].to_owned(),
                format!("<{params}>"),
                format!("<{params}>(::core::marker::PhantomData<({params},)>)"),
            )
        };
        let bounds = generics.where_clause.as_ref().map(|w| &source[w.span().byte_range()]).unwrap_or("");
        for copied in [decl.as_str(), bounds] {
            exclude(copied, "Self", "callback bounds depend on Self")?;
        }
        let witness = format!("__Rattle{name}Site{i}");
        let receiver = format!("crate::__rattle_callback::Stamp<{witness}{args}>");
        let mut common = format!(
            "{{\n            struct {witness}{marker};\n            impl{decl} {api} for {receiver} {bounds} {{\n"
        );
        let mut bindings = BTreeMap::new();
        for f in &body.fields {
            let Member::Named(ident) = &f.member else { bail!("unnamed callback binding") };
            ensure!(f.attrs.iter().all(|a| a.path().is_ident("cfg")), "unsupported callback binding attribute");
            ensure!(bindings.insert(ident.to_string(), &f.expr).is_none(), "duplicate callback binding");
        }
        let mut targets = Vec::new();
        for slot in slots {
            let callback = bindings.remove(&slot.name).context("missing callback binding")?;
            let Expr::Path(path) = callback else { bail!("callback must be a direct function item") };
            ensure!(path.attrs.is_empty() && path.qself.is_none(), "callback must be a free function");
            let range = callback.span().byte_range();
            exclude(&source[range.clone()], "Self", "callback item depends on Self")?;
            let target = file.target(range.start)?;
            common.push_str(&format!(
                "                #[inline(always)]\n                {} {{\n                    ",
                slot.method
            ));
            if slot.unsafe_call {
                common.push_str("unsafe { ");
            }
            targets.push((common.len(), target.to_owned()));
            common.push_str(&source[range]);
            common.push_str(&format!("({})", slot.arguments));
            if slot.unsafe_call {
                common.push_str(" }")
            }
            common.push_str("\n                }\n");
        }
        ensure!(bindings.is_empty(), "inactive or extra callback entries");
        common.push_str(&format!("            }}\n            let __rattle_slot: {name} = "));
        let end = ";\n            __rattle_slot\n        }";
        let rust = format!(
            "{common}{name}(&crate::__rattle_callback::Stamp::<{witness}{args}>(::core::marker::PhantomData)){end}"
        );
        let native = format!("{common}crate::__rattle_callback::Pick::<{receiver}>(::core::marker::PhantomData){end}");
        Ok(Edit { range: address.span().byte_range(), rust, native: Some(native), targets, ..Edit::default() })
    }
}

// Record uses from syntax independently of the compiler view. The two
// inventories must agree, including when a module is included twice.
#[derive(Default)]
struct Scan<'ast> {
    function: Option<&'ast Signature>,
    in_generic_impl: bool,
    bindings: BTreeMap<usize, (&'ast Signature, &'ast syn::ExprReference, &'ast syn::ExprStruct)>,
    reads: BTreeMap<usize, (&'ast syn::ExprField, &'ast syn::ExprCall)>,
    references: Vec<&'ast syn::TypeReference>,
}

impl<'ast> Visit<'ast> for Scan<'ast> {
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let old = self.in_generic_impl;
        self.in_generic_impl = !item.generics.params.is_empty();
        visit::visit_item_impl(self, item);
        self.in_generic_impl = old;
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        let old = self.function.replace(&item.sig);
        visit::visit_item_fn(self, item);
        self.function = old;
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        let old = self.function;
        self.function = (!self.in_generic_impl).then_some(&item.sig);
        visit::visit_impl_item_fn(self, item);
        self.function = old;
    }

    fn visit_expr_closure(&mut self, item: &'ast syn::ExprClosure) {
        let old = self.function.take();
        visit::visit_expr_closure(self, item);
        self.function = old;
    }

    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(sig) = self.function
            && let Some(init) = &l.init
            && init.diverge.is_none()
            && let Expr::Reference(r) = &*init.expr
            && let Expr::Struct(body) = &*r.expr
        {
            self.bindings.insert(body.span().byte_range().start, (sig, r, body));
        }
        visit::visit_local(self, l);
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if let Expr::Paren(p) = &*call.func
            && p.attrs.is_empty()
            && let Expr::Field(field) = &*p.expr
            && field.attrs.is_empty()
            && let Member::Named(id) = &field.member
        {
            self.reads.insert(id.span().byte_range().start, (field, call));
        }
        visit::visit_expr_call(self, call);
    }

    fn visit_field(&mut self, f: &'ast syn::Field) {
        if matches!(f.vis, syn::Visibility::Inherited)
            && let Type::Reference(r) = &f.ty
        {
            self.references.push(r);
        }
        visit::visit_field(self, f);
    }

    fn visit_signature(&mut self, s: &'ast Signature) {
        if s.abi.is_none() {
            for arg in &s.inputs {
                if let syn::FnArg::Typed(arg) = arg
                    && let Type::Reference(r) = &*arg.ty
                {
                    self.references.push(r);
                }
            }
            if let syn::ReturnType::Type(_, out) = &s.output
                && let Type::Reference(r) = &**out
            {
                self.references.push(r);
            }
        }
        visit::visit_signature(self, s);
    }

    // A direct, read-only load of a stored table word. Do not permit
    // arbitrary uses of a reference to the table as a generic argument.
    fn visit_expr_unary(&mut self, u: &'ast syn::ExprUnary) {
        let mut operand = &*u.expr;
        while let Expr::Paren(p) = operand {
            operand = &p.expr;
        }
        if matches!(u.op, syn::UnOp::Deref(_))
            && let Expr::Cast(c) = operand
            && let Type::Ptr(p) = &*c.ty
            && p.const_token.is_some()
            && let Type::Reference(r) = &*p.elem
        {
            self.references.push(r);
        }
        visit::visit_expr_unary(self, u);
    }
}

fn identifiers(tokens: proc_macro2::TokenStream, name: &str, sites: &mut BTreeSet<usize>) {
    use proc_macro2::TokenTree;
    use syn::ext::IdentExt;
    for t in tokens {
        match t {
            TokenTree::Group(g) => identifiers(g.stream(), name, sites),
            TokenTree::Ident(i) if i.unraw() == name => {
                sites.insert(i.span().byte_range().start);
            }
            _ => (),
        }
    }
}

pub(super) fn exclude(text: &str, name: &str, why: &str) -> Result<()> {
    let mut actual = BTreeSet::new();
    identifiers(text.parse().map_err(|_| anyhow::anyhow!("invalid source tokens"))?, name, &mut actual);
    ensure!(actual.is_empty(), "{why}: {name}");
    Ok(())
}

pub(super) fn table_name(text: &str, offset: usize) -> Result<String> {
    let item = syn::parse_file(text)?
        .items
        .into_iter()
        .find_map(|it| match it {
            Item::Struct(s) if s.ident.span().byte_range().start == offset => Some(s.ident),
            _ => None,
        })
        .context("need an unambiguous module-level callback table")?;
    Ok(item.to_string())
}

pub(super) fn edits(text: &str, info: &File) -> Result<Vec<Edit>> {
    let parsed = syn::parse_file(text)?;
    let mut scan = Scan::default();
    scan.visit_file(&parsed);
    let mut changes = vec![];
    for sites in &info.tables {
        let item = parsed
            .items
            .iter()
            .find_map(|it| match it {
                Item::Struct(s) if s.ident.span().byte_range().start == sites.declaration => Some(s),
                _ => None,
            })
            .context("need an unambiguous module-level callback table")?;
        ensure!(
            item.attrs.iter().all(|a| a.path().is_ident("doc")) && matches!(item.vis, syn::Visibility::Inherited),
            "callback table with attributes, explicit representation or external visibility"
        );
        let name = item.ident.to_string();
        ensure!(name.is_ascii() && !name.starts_with("r#"), "unsupported table name");
        let syn::Fields::Named(fields) = &item.fields else { bail!("callback table needs named fields") };
        let mut slots = Vec::new();
        for field in &fields.named {
            let start = field.ident.as_ref().unwrap().span().byte_range().start;
            ensure!(sites.slots.contains(&start), "inactive or ambiguous callback field at {start}");
            slots.push(Slot::new(field, text, info)?);
        }
        ensure!(slots.len() == sites.slots.len(), "missing callback field");
        let table =
            Table { name: name.clone(), api: format!("__Rattle{name}Methods"), source: text, file: info, slots };
        changes.push(table.definition(item.span().byte_range()));
        let mut allowed = BTreeSet::from([sites.declaration]);
        let mut generic = false;
        for (i, site) in sites.literals.iter().enumerate() {
            let &(sig, address, body) =
                scan.bindings.get(site).context("callback table needs a local immutable &Table literal")?;
            generic |= !sig.generics.params.is_empty();
            allowed.insert(*site);
            changes.push(table.binding(sig, address, body, i)?);
        }
        ensure!(generic, "callback table does not need generic promotion");
        for site in &sites.reads {
            let &(field, call) = scan.reads.get(site).context("callback fields may only be read in direct calls")?;
            let Member::Named(member) = &field.member else { unreachable!() };
            let base = &text[field.base.span().byte_range()];
            let prefix = format!("({base}).methods().");
            let rust = format!("{prefix}{member}");
            changes.push(Edit {
                range: call.func.span().byte_range(),
                rust,
                read: Some((prefix.len(), tag(&name, &member.to_string()))),
                ..Edit::default()
            });
        }
        let mut references = 0;
        for r in &scan.references {
            if let Type::Path(t) = &*r.elem
                && t.qself.is_none()
                && t.path.is_ident(name.as_str())
            {
                ensure!(
                    r.mutability.is_none() && r.lifetime.as_ref().is_some_and(|l| l.ident == "static"),
                    "expected &'static {name}"
                );
                references += 1;
                allowed.insert(t.span().byte_range().start);
                changes.push(Edit { range: r.span().byte_range(), rust: name.clone(), ..Edit::default() });
            }
        }
        ensure!(references > 0, "callback reference does not have a static storage site");
        let mut actual = BTreeSet::new();
        identifiers(text.parse().map_err(|_| anyhow::anyhow!("invalid source tokens"))?, &name, &mut actual);
        ensure!(actual == allowed, "unaccounted use of {name} (including patterns, aliases and macros)");
    }
    Ok(changes)
}
