//! Only direct, shared references become values. Mutating through
//! the wrapper, exporting it by raw pointer and generic unsized users
//! would require different interfaces.
use super::{edit::Plan, *};
use syn::{
    Expr, Item, ItemImpl, Type,
    spanned::Spanned,
    visit::{self, Visit},
};

fn direct(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}
fn simple(expression: &Expr, name: &str) -> bool {
    matches!(expression,Expr::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}
fn field(expression: &Expr, name: &str) -> bool {
    matches!(expression,Expr::Field(f) if simple(&f.base,"self") &&
        matches!(&f.member,syn::Member::Named(n) if n==name))
}

struct References<'a, 'b> {
    plan: &'a mut Plan<'b>,
    name: &'a str,
    invalid: bool,
}

// Transform the whole reference, never just the identifier. In
// particular &mut, pointers and qualified associated forms cannot
// silently acquire the new representation.
impl<'ast> Visit<'ast> for References<'_, '_> {
    fn visit_type_reference(&mut self, t: &'ast syn::TypeReference) {
        if direct(&t.elem, self.name) {
            if t.mutability.is_some() {
                self.invalid = true;
                return;
            }
            let lt = t.lifetime.as_ref().map_or_else(|| "'_".to_owned(), ToString::to_string);
            self.plan.replace(t.span().byte_range(), format!("{}<{lt}>", self.name));
        } else {
            visit::visit_type_reference(self, t);
        }
    }
    fn visit_type_path(&mut self, t: &'ast syn::TypePath) {
        if t.path.segments.last().is_some_and(|s| s.ident == self.name) {
            self.invalid = true;
        }
        visit::visit_type_path(self, t);
    }
}

struct Body<'a, 'b> {
    plan: &'a mut Plan<'b>,
    name: &'a str,
    field: &'a str,
    element: &'a str,
    argument: Option<&'a str>,
    invalid: bool,
}

fn pointer(ty: &Type) -> Option<&Type> {
    let Type::Ptr(p) = ty else { return None };
    (p.const_token.is_some() && p.mutability.is_none()).then_some(&p.elem)
}
impl Body<'_, '_> {
    fn construct(&mut self, e: &syn::ExprUnsafe) -> Option<()> {
        let input = self.argument?;
        let [syn::Stmt::Expr(Expr::Reference(address), None)] = e.block.stmts.as_slice() else { return None };
        let Expr::Unary(deref) = &*address.expr else { return None };
        let Expr::Paren(group) = &*deref.expr else { return None };
        let Expr::Cast(outer) = &*group.expr else { return None };
        let Expr::Cast(inner) = &*outer.expr else { return None };
        let Type::Slice(slice) = pointer(&inner.ty)? else { return None };
        if address.mutability.is_some()
            || !matches!(deref.op, syn::UnOp::Deref(_))
            || !direct(pointer(&outer.ty)?, self.name)
            || !direct(&slice.elem, self.element)
            || !simple(&inner.expr, input)
            || self.plan.constructor.is_some()
        {
            return None;
        }
        self.plan.constructor = Some(group.span().byte_range().start);
        self.plan.replace(
            e.unsafe_token.span.byte_range().start..e.block.span().byte_range().end,
            format!("Self {{ {}: {input} }}", self.field),
        );
        Some(())
    }
}

impl<'ast> Visit<'ast> for Body<'_, '_> {
    fn visit_expr_unsafe(&mut self, e: &'ast syn::ExprUnsafe) {
        if self.construct(e).is_none() {
            self.invalid = true;
        }
    }
    fn visit_expr_reference(&mut self, e: &'ast syn::ExprReference) {
        if e.mutability.is_none() && field(&e.expr, self.field) {
            self.plan.borrows.insert(e.expr.span().byte_range().start);
            self.plan.replace(e.and_token.span.byte_range(), "");
        } else {
            visit::visit_expr_reference(self, e);
        }
    }
    fn visit_expr_method_call(&mut self, e: &'ast syn::ExprMethodCall) {
        if e.method == "as_ref" && e.args.is_empty() && e.turbofish.is_none() && field(&e.receiver, self.field) {
            self.plan.identities.insert(e.receiver.span().byte_range().start);
            self.plan.replace(e.dot_token.span.byte_range().start..e.span().byte_range().end, "");
        } else {
            visit::visit_expr_method_call(self, e);
        }
    }
}

struct Output<'a, 'b> {
    plan: &'a mut Plan<'b>,
    factory: bool,
    changed: bool,
    invalid: bool,
}
impl<'ast> Visit<'ast> for Output<'_, '_> {
    fn visit_type_reference(&mut self, t: &'ast syn::TypeReference) {
        if t.lifetime.is_some() || t.mutability.is_some() {
            self.invalid = true;
            return;
        }
        if self.factory {
            if !direct(&t.elem, "Self") {
                self.invalid = true;
                return;
            }
            self.plan.replace(t.and_token.span.byte_range(), "");
        } else {
            self.plan.insert(t.and_token.span.byte_range().end, format!("{LIFE} "));
        }
        self.changed = true;
    }
    fn visit_lifetime(&mut self, lt: &'ast syn::Lifetime) {
        if self.factory || lt.ident != "_" {
            self.invalid = true;
            return;
        }
        self.plan.replace(lt.span().byte_range(), LIFE);
        self.changed = true;
    }
}

fn inherent(
    plan: &mut Plan<'_>,
    view: &ItemImpl,
    owner: &ItemImpl,
    methods: &BTreeSet<String>,
    e: &Evidence,
) -> Result<()> {
    let ty = &e.name;
    ensure!(view.generics.params.is_empty() && view.generics.where_clause.is_none(), "generic unsized wrapper");
    plan.insert(view.impl_token.span.byte_range().end, format!("<{LIFE}>"));
    plan.insert(view.self_ty.span().byte_range().end, format!("<{LIFE}>"));
    let generics = if owner.generics.params.is_empty() { "" } else { plan.snippet(&owner.generics)? };
    let owner_ty = plan.snippet(owner.self_ty.as_ref())?;
    let mut forward = String::new();
    for item in &view.items {
        let syn::ImplItem::Fn(f) = item else { bail!("unsupported member of a slice view") };
        let sig = &f.sig;
        ensure!(
            sig.generics.params.is_empty()
                && sig.generics.where_clause.is_none()
                && sig.asyncness.is_none()
                && sig.unsafety.is_none()
                && sig.abi.is_none()
                && sig.variadic.is_none()
                && f.attrs.iter().all(|a| ["doc", "inline", "allow", "must_use"].iter().any(|k| a.path().is_ident(k))),
            "unsupported slice view method"
        );
        let argument = if let Some(recv) = sig.receiver() {
            ensure!(
                recv.reference.as_ref().is_some_and(|(_, lt)| lt.is_none())
                    && recv.mutability.is_none()
                    && recv.colon_token.is_none()
                    && recv.attrs.is_empty(),
                "view method needs a shared receiver"
            );
            plan.replace(recv.span().byte_range(), "self");
            if matches!(f.vis, syn::Visibility::Public(_)) && !methods.contains(&sig.ident.to_string()) {
                ensure!(sig.constness.is_none(), "cannot delegate an unsized const method through Deref");
                let mut args = vec![];
                for param in sig.inputs.iter().skip(1) {
                    let syn::FnArg::Typed(t) = param else { bail!("invalid receiver") };
                    let syn::Pat::Ident(binding) = &*t.pat else { bail!("destructured view argument") };
                    ensure!(
                        t.attrs.is_empty() && binding.by_ref.is_none() && binding.subpat.is_none(),
                        "attributed or indirect view argument"
                    );
                    args.push(binding.ident.to_string());
                }
                let method = &sig.ident;
                let signature = plan.snippet(sig)?;
                ensure!(!signature.contains("Self"), "owner delegate would change Self");
                ensure!(
                    plan.forwards.insert(method.to_string(), method.span().byte_range().start).is_none(),
                    "ambiguous forwarding method"
                );
                forward.push_str(&format!(
                    "    #[inline]\n    pub {signature} {{ {}::Deref::deref(self).{method}({}) }}\n",
                    plan.module,
                    args.join(", ")
                ));
            }
            None
        } else {
            let Some(syn::FnArg::Typed(input)) = sig.inputs.first() else { bail!("missing view input") };
            let syn::Pat::Ident(binding) = &*input.pat else { bail!("unnamed borrowed slice") };
            let Type::Reference(t) = &*input.ty else { bail!("view constructor needs a slice") };
            ensure!(
                sig.inputs.len() == 1
                    && t.mutability.is_none()
                    && t.lifetime.is_none()
                    && matches!(&*t.elem,Type::Slice(s) if direct(&s.elem,&e.element))
                    && binding.by_ref.is_none()
                    && binding.subpat.is_none()
                    && binding.mutability.is_none(),
                "unsupported slice input"
            );
            plan.insert(t.and_token.span.byte_range().end, format!("{LIFE} "));
            Some(binding.ident.to_string())
        };
        let mut output = Output { plan, factory: argument.is_some(), changed: false, invalid: false };
        output.visit_return_type(&sig.output);
        ensure!(!output.invalid && (argument.is_none() || output.changed), "ambiguous view lifetime");
        let mut body = Body {
            plan,
            name: ty,
            field: &e.field,
            element: &e.element,
            argument: argument.as_deref(),
            invalid: false,
        };
        body.visit_block(&f.block);
        ensure!(!body.invalid, "unrecognized unsafe operation in view method");
    }
    if !forward.is_empty() {
        plan.generated.push_str(&format!("\nimpl{generics} {owner_ty} {{\n{forward}}}\n"));
    }
    Ok(())
}

fn plain_attrs(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| ["doc", "inline", "allow", "must_use"].iter().any(|k| a.path().is_ident(k)))
}

fn owner_impl(item: &ItemImpl, name: &str) -> bool {
    matches!(&*item.self_ty,Type::Path(p) if p.qself.is_none() && p.path.leading_colon.is_none()
        && p.path.segments.len()==1 && p.path.segments[0].ident==name)
}

fn projection(plan: &mut Plan<'_>, item: &ItemImpl, e: &Evidence, role: &str) -> Result<()> {
    let Some((None, path, _)) = &item.trait_ else { bail!("missing borrowed view trait") };
    ensure!(
        item.unsafety.is_none()
            && item.defaultness.is_none()
            && plain_attrs(&item.attrs)
            && owner_impl(item, &e.owner)
            && item.generics.where_clause.is_none()
            && item.generics.params.iter().all(|p| matches!(p,syn::GenericParam::Const(c)
            if c.attrs.is_empty() && direct(&c.ty,"usize") && c.default.is_none())),
        "invalid slice view projection owner"
    );
    if let Some(lt) = item.generics.lt_token {
        plan.insert(lt.span.byte_range().end, format!("{LIFE}, "));
    } else {
        plan.insert(item.impl_token.span.byte_range().end, format!("<{LIFE}>"));
    }
    let method = match role {
        "AsRef" => "as_ref",
        "Borrow" => "borrow",
        "Deref" => "deref",
        _ => bail!("unknown slice projection"),
    };
    let module = &plan.module;
    plan.replace(path.span().byte_range(), format!("{module}::{role}<{LIFE}>"));
    let view = format!("{}<{LIFE}>", e.name);
    let mut seen = false;
    let mut target = false;
    for part in &item.items {
        match part {
            syn::ImplItem::Type(t)
                if role == "Deref"
                    && t.ident == "Target"
                    && direct(&t.ty, &e.name)
                    && t.generics.params.is_empty()
                    && !target
                    && plain_attrs(&t.attrs) =>
            {
                plan.replace(t.ident.span().byte_range(), "Ref");
                plan.replace(t.ty.span().byte_range(), view.clone());
                target = true;
            }
            syn::ImplItem::Fn(f) if f.sig.ident == method && !seen && plain_attrs(&f.attrs) => {
                let sig = &f.sig;
                let recv = sig.receiver().context("missing projection receiver")?;
                let syn::ReturnType::Type(_, ret) = &sig.output else { bail!("missing projection result") };
                ensure!(
                    sig.inputs.len() == 1
                        && sig.generics.params.is_empty()
                        && sig.generics.where_clause.is_none()
                        && recv.reference.as_ref().is_some_and(|(_, lt)| lt.is_none())
                        && recv.colon_token.is_none()
                        && recv.mutability.is_none()
                        && recv.attrs.is_empty()
                        && matches!(&**ret,Type::Reference(t) if t.mutability.is_none() && t.lifetime.is_none()
                        && direct(&t.elem,&e.name)),
                    "indirect slice projection"
                );
                plan.replace(recv.span().byte_range(), format!("&{LIFE} self"));
                plan.replace(ret.span().byte_range(), if role == "Deref" { "Self::Ref".into() } else { view.clone() });
                seen = true;
            }
            _ => bail!("unsupported member of projected trait"),
        }
    }
    ensure!(seen && target == (role == "Deref"), "incomplete slice projection");
    if role == "Deref" {
        plan.adapter = format!("pub trait Deref<{LIFE}> {{ type Ref: Copy; fn deref(&{LIFE} self) -> Self::Ref; }}");
        plan.generated.push_str(&format!("    {}\n", plan.adapter));
    } else {
        plan.generated
            .push_str(&format!("    pub trait {role}<{LIFE}> {{ fn {method}(&{LIFE} self) -> super::{view}; }}\n"));
    }
    Ok(())
}

pub(super) fn plan<'a>(text: &'a str, e: &Evidence) -> Result<Plan<'a>> {
    let file = syn::parse_file(text)?;
    let module = format!("__bald_view_{}", &digest_bytes(text.as_bytes())[..16]);
    ensure!(!text.contains(LIFE) && !text.contains(&module), "view helper name collision");
    let mut plan = Plan::new(text, module);
    plan.generated = format!("\n#[doc(hidden)]\npub mod {} {{\n", plan.module);
    let mut definition = false;
    let mut methods = BTreeSet::new();
    let mut deref = None;
    let mut view = None;
    let mut comparison = None;
    for item in &file.items {
        match item {
            Item::Struct(s) if s.ident == e.name => {
                let mut fields = s.fields.iter();
                let f = fields.next().context("missing slice field")?;
                ensure!(
                    !definition
                        && s.ident.span().byte_range().start == e.site
                        && fields.next().is_none()
                        && f.ident.as_ref().is_some_and(|n| n == &e.field)
                        && matches!(f.vis, syn::Visibility::Inherited)
                        && matches!(&f.ty,Type::Slice(t) if direct(&t.elem,&e.element))
                        && matches!(s.vis, syn::Visibility::Public(_))
                        && s.generics.params.is_empty()
                        && s.generics.where_clause.is_none()
                        && plain_attrs(&f.attrs)
                        && s.attrs
                            .iter()
                            .all(|a| ["derive", "doc", "repr", "allow"].iter().any(|k| a.path().is_ident(k))),
                    "unsupported view declaration"
                );
                plan.insert(s.vis.span().byte_range().start, "#[derive(Clone, Copy)]\n");
                plan.insert(s.ident.span().byte_range().end, format!("<{LIFE}>"));
                plan.insert(f.ty.span().byte_range().start, format!("&{LIFE} "));
                definition = true;
                continue;
            }
            Item::Impl(i) => {
                let location = i.impl_token.span.byte_range().start;
                if let Some(role) = e.projections.get(&location) {
                    projection(&mut plan, i, e, role)?;
                    plan.projections.insert(location, role.clone());
                    if role == "Deref" {
                        deref = Some(i);
                    }
                    continue;
                }
                if direct(&i.self_ty, &e.name) {
                    if e.equality.is_some_and(|(offset, _)| offset == location) {
                        comparison = Some(i);
                    }
                    if i.trait_.is_none() {
                        ensure!(plain_attrs(&i.attrs) && view.replace(i).is_none(), "ambiguous inherent view methods");
                    } else {
                        plan.insert(i.self_ty.span().byte_range().end, "<'_>");
                        let mut refs = References { plan: &mut plan, name: &e.name, invalid: false };
                        for part in &i.items {
                            refs.visit_impl_item(part);
                        }
                        ensure!(!refs.invalid, "indirect view in trait implementation");
                    }
                    continue;
                }
                if i.trait_.is_none() && owner_impl(i, &e.owner) {
                    for part in &i.items {
                        if let syn::ImplItem::Fn(f) = part {
                            methods.insert(f.sig.ident.to_string());
                        }
                    }
                }
            }
            _ => {}
        }
        let mut refs = References { plan: &mut plan, name: &e.name, invalid: false };
        refs.visit_item(item);
        ensure!(!refs.invalid, "unsized view must be used under a direct shared reference");
    }
    ensure!(definition && plan.projections == e.projections, "slice view declarations must be at the crate root");
    plan.generated.push_str("}\n");
    inherent(
        &mut plan,
        view.context("missing view methods")?,
        deref.context("missing owner dereference")?,
        &methods,
        e,
    )?;
    ensure!(plan.constructor == Some(e.cast), "expected one transparent shared slice conversion");
    if let Some((_, method)) = e.equality {
        owner_comparison(&mut plan, comparison.context("missing owner comparison")?, method, deref.unwrap(), e)?;
    }
    Ok(plan)
}

// Originally &View == &Owner goes through the standard library's
// PartialEq implementation for pairs of shared references. View now
// carries the reference directly. Keep the right-hand borrow as is.
fn owner_comparison(plan: &mut Plan<'_>, i: &ItemImpl, method: usize, deref: &ItemImpl, e: &Evidence) -> Result<()> {
    let Some((None, path, _)) = &i.trait_ else { bail!("missing equality trait") };
    let Some(last) = path.segments.last() else { bail!("missing comparison path") };
    let syn::PathArguments::AngleBracketed(args) = &last.arguments else { bail!("missing comparison owner") };
    let Some(syn::GenericArgument::Type(rhs)) = args.args.first() else { bail!("indirect comparison") };
    let [syn::ImplItem::Fn(f)] = i.items.as_slice() else { bail!("comparison must have only eq") };
    let generics = |item: &ItemImpl| -> Result<&str> {
        if item.generics.params.is_empty() { Ok("") } else { plan.snippet(&item.generics) }
    };
    let owner = plan.snippet(rhs)?;
    ensure!(
        plain_attrs(&i.attrs)
            && plain_attrs(&f.attrs)
            && f.sig.ident == "eq"
            && f.sig.ident.span().byte_range().start == method
            && args.args.len() == 1
            && i.generics.where_clause.is_none()
            && generics(i)? == generics(deref)?
            && owner == plan.snippet(&*deref.self_ty)?,
        "owner comparison needs the same generic parameters as Deref"
    );
    plan.generated.push_str(&format!(
        "\nimpl{} ::core::cmp::PartialEq<&{owner}> for {}<'_> {{\n    #[inline]\n    fn eq(&self, other: &&{owner}) -> bool {{\n        ::core::cmp::PartialEq::<{owner}>::eq(self, *other)\n    }}\n}}\n",
        generics(i)?,e.name));
    Ok(())
}
