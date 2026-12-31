//! Only replace the operations whose pointer representation changes.
//! Constructor logic, allocator calls, and the raw transfer stay in place.
use super::*;
use Role::*;
use syn::{Expr, ImplItem, ImplItemFn, Item, Pat, ReturnType, Stmt, spanned::Spanned, visit::Visit};
use trace::{Bodies, Body, Checks, Role, Roles};

fn plain(input: &Input, node: &impl Spanned, expected: &str) -> Result<()> {
    let tokens = |s: &str| {
        s.parse::<proc_macro2::TokenStream>()
            .map(|t| t.to_string())
            .map_err(|_| anyhow::anyhow!("invalid ownership expression"))
    };
    let got = input.at(node.span().byte_range())?;
    ensure!(tokens(got)? == tokens(expected)?, "unexpected ownership expression {got}");
    Ok(())
}
fn sized(input: &mut Input, param: &syn::TypeParam) -> Result<()> {
    let Some(syn::TypeParamBound::Trait(maybe)) = param.bounds.last() else { return Ok(()) };
    if matches!(maybe.modifier, syn::TraitBoundModifier::Maybe(_)) && maybe.path.is_ident("Sized") {
        let first = param.bounds.iter().rev().nth(1).map(|b| b.span()).unwrap_or(param.ident.span());
        input.set(first.byte_range().end..maybe.span().byte_range().end, "");
    }
    Ok(())
}
fn name(t: &Type) -> Option<String> {
    let Type::Path(p) = t else { return None };
    p.path.segments.last().map(|s| s.ident.to_string())
}
fn pointer_type(input: &mut Input, t: &Type, param: &str) -> Result<()> {
    let Type::Path(p) = t else { bail!("expected non-null pointer type") };
    let Some(last) = p.path.segments.last() else { bail!("missing pointer path") };
    let syn::PathArguments::AngleBracketed(a) = &last.arguments else { bail!("missing pointee") };
    let arg = a.args.first().context("missing pointee")?;
    ensure!(a.args.len() == 1);
    plain(input, arg, param)?;
    input.set(arg.span().byte_range(), format!("[{param}]"));
    Ok(())
}
fn borrowed(input: &mut Input, t: &Type, param: &str, mutable: bool) -> Result<()> {
    let Type::Reference(r) = t else { bail!("missing borrowed result") };
    ensure!(r.mutability.is_some() == mutable, "unexpected result borrow");
    plain(input, &r.elem, param)?;
    input.set(r.elem.span().byte_range(), format!("[{param}]"));
    Ok(())
}
fn tail(f: &ImplItemFn) -> Result<&Expr> {
    let [Stmt::Expr(e, None)] = f.block.stmts.as_slice() else { bail!("nontrivial owner method {}", f.sig.ident) };
    Ok(e)
}
fn unsafe_tail(f: &ImplItemFn) -> Result<(&syn::ExprUnsafe, &Expr)> {
    let Expr::Unsafe(block) = tail(f)? else { bail!("expected direct unsafe block") };
    let [Stmt::Expr(e, None)] = block.block.stmts.as_slice() else { bail!("nontrivial unsafe body") };
    Ok((block, e))
}
fn argument(f: &ImplItemFn) -> Result<(&syn::Ident, &Type)> {
    let Some(syn::FnArg::Typed(p)) = f.sig.inputs.first() else { bail!("missing direct parameter") };
    let Pat::Ident(id) = &*p.pat else { bail!("nontrivial ownership pattern") };
    ensure!(id.by_ref.is_none() && id.subpat.is_none());
    Ok((&id.ident, &p.ty))
}

fn identify(
    input: &mut Input,
    bodies: &Bodies,
    at: usize,
    pointer: bool,
    roles: &mut Roles,
) -> Result<(String, String)> {
    let file = syn::parse_file(&input.source)?;
    let Some(Item::Struct(s)) = file.items.iter().find(|i| i.span().byte_range().contains(&at)) else {
        bail!("unresolved ownership declaration")
    };
    let param = s.generics.type_params().next().context("missing pointee")?;
    let param_name = param.ident.to_string();
    let name = s.ident.to_string();
    sized(input, param)?;
    let field = if pointer {
        ensure!(!matches!(s.vis, syn::Visibility::Public(_)), "exposed inner pointer");
        let first = s.fields.iter().next().context("missing pointer")?;
        pointer_type(input, &first.ty, &param_name)?;
        first.ident.as_ref().context("unnamed pointer")?.to_string()
    } else {
        roles.owner = name.clone();
        String::new()
    };
    let all = bodies.get(&input.path).context("no active owner bodies")?;
    for item in &file.items {
        let Item::Impl(i) = item else { continue };
        let site = input.sites.get(&i.self_ty.span().byte_range().start);
        if self::name(&i.self_ty).as_deref() != Some(name.as_str())
            || !matches!((pointer, site), (true, Some(Site::Pointer)) | (false, Some(Site::Slice(_) | Site::Other(_))))
        {
            continue;
        }
        let t = i.generics.type_params().next().context("concrete owner impl")?;
        let generic = t.ident.to_string();
        sized(input, t)?;
        let slice = input.sites.get(&i.self_ty.span().byte_range().start).is_some_and(|s| matches!(s, Site::Slice(_)));
        for method in &i.items {
            let ImplItem::Fn(f) = method else { continue };
            let mut in_method = all.range(f.span().byte_range());
            let Some((_, body)) = in_method.next() else { continue };
            ensure!(
                in_method.next().is_none() && body.key.ends_with(&format!("::{}", f.sig.ident)),
                "nested or generated body in {}",
                f.sig.ident
            );
            let ReturnType::Type(_, result) = &f.sig.output else {
                ensure!(!pointer && body.key.ends_with("::ops::Drop>::drop"), "unexpected void owner method");
                roles.add(Destroy, body, &generic)?;
                continue;
            };
            let role = if pointer {
                if body.key.ends_with("::clone::Clone>::clone") {
                    plain(input, tail(f)?, "*self")?;
                    continue;
                }
                match result.as_ref() {
                    Type::Ptr(_) => Data,
                    Type::Reference(r) if r.mutability.is_some() => Write,
                    Type::Reference(_) => Read,
                    Type::Path(p) if p.path.is_ident("Self") => Initialize,
                    Type::Path(_) => Words,
                    _ => bail!("unsupported pointer projection"),
                }
            } else if slice && i.trait_.is_none() {
                Construct
            } else if body.key.ends_with("::ops::Deref>::deref") {
                Deref
            } else if body.key.ends_with("::ops::DerefMut>::deref_mut") {
                DerefMut
            } else if i.trait_.is_none() && matches!(&**result, Type::Reference(_)) {
                Leak
            } else if i.trait_.is_none() && matches!(&**result,Type::Path(p) if p.path.is_ident("Self")) {
                Raw
            } else {
                bail!("unclassified owner method {}", f.sig.ident)
            };
            roles.add(role, body, &generic)?;
        }
    }
    Ok((name, field))
}

pub(super) fn provider(unit: &mut Unit, family: &Family, bodies: &Bodies, roles: &mut Roles) -> Result<()> {
    let pointer = unit.inputs.get_mut(&family.pointer).context("pointer source missing")?;
    let (pointer_name, field) = identify(pointer, bodies, family.pointer_at, true, roles)?;
    ensure!(family.pointer_name == pointer_name, "unexpected pointer type");
    let owner = unit.inputs.get_mut(&family.owner).context("owner source missing")?;
    let (owner_name, _) = identify(owner, bodies, family.owner_at, false, roles)?;
    roles.complete()?;
    for (path, expected) in [(&family.pointer, &pointer_name), (&family.owner, &owner_name)] {
        let input = unit.inputs.get_mut(path).unwrap();
        let file = syn::parse_file(&input.source)?;
        for item in &file.items {
            let Item::Impl(i) = item else { continue };
            let site = input.sites.get(&i.self_ty.span().byte_range().start);
            if name(&i.self_ty).as_deref() != Some(expected.as_str())
                || !matches!(
                    (path == &family.pointer, site),
                    (true, Some(Site::Pointer)) | (false, Some(Site::Slice(_) | Site::Other(_)))
                )
            {
                continue;
            }
            let t = i.generics.type_params().next().context("concrete owner impl")?.ident.to_string();
            for method in &i.items {
                if let ImplItem::Type(a) = method
                    && a.ident == "Target"
                {
                    plain(input, &a.ty, &t)?;
                    input.set(a.ty.span().byte_range(), format!("[{t}]"));
                }
                let ImplItem::Fn(f) = method else { continue };
                let Some((_, body)) = bodies[path].range(f.span().byte_range()).next() else { continue };
                if let Some(role) = roles.role(&body.key)? {
                    adapt(input, f, &t, &field, body, roles, role)?;
                }
            }
        }
    }
    Ok(())
}

fn adapt(
    input: &mut Input,
    f: &ImplItemFn,
    t: &str,
    field: &str,
    body: &Body,
    roles: &Roles,
    role: Role,
) -> Result<()> {
    let result = match &f.sig.output {
        ReturnType::Type(_, ty) => Some(ty.as_ref()),
        _ => None,
    };
    let data = roles.method(Data)?;
    let words = roles.method(Words)?;
    match role {
        Raw | Initialize => {
            let (arg, ty) = argument(f)?;
            plain(input, ty, &format!("*mut {t}"))?;
            ensure!(f.sig.unsafety.is_some(), "expected unsafe handoff");
            input.set(ty.span().byte_range(), format!("::core::ptr::NonNull<[{t}]>"));
            if role == Initialize {
                let (block, init) = unsafe_tail(f)?;
                let Expr::Struct(s) = init else { bail!("nontrivial pointer constructor") };
                ensure!(s.fields.len() == 2 && s.rest.is_none());
                let first = s.fields.first().unwrap();
                plain(input, &first.member, field)?;
                let Expr::Call(make) = &first.expr else { bail!("missing non-null constructor") };
                ensure!(make.args.len() == 1);
                plain(input, make.args.first().unwrap(), &arg.to_string())?;
                input.set(first.expr.span().byte_range(), arg.to_string());
                input.set(block.unsafe_token.span.byte_range(), "");
                input.set(block.block.brace_token.span.open().byte_range(), "");
                input.set(block.block.brace_token.span.close().byte_range(), "");
            } else {
                let [_, ctor] = body.calls.as_slice() else { bail!("nontrivial raw transfer") };
                ensure!(roles.role(&ctor.target)? == Some(Initialize), "raw transfer bypassed the pointer constructor");
            }
        }
        Data => {
            let last = tail(f)?;
            plain(input, last, &format!("self.{field}.as_ptr()"))?;
            let end = last.span().byte_range().end;
            input.set(end..end, format!(".cast::<{t}>()"));
        }
        Words => {
            plain(input, tail(f)?, &format!("self.{field}"))?;
            pointer_type(input, result.unwrap(), t)?;
        }
        Read | Write | Leak | Deref | DerefMut => {
            borrowed(input, result.unwrap(), t, matches!(role, Write | Leak | DerefMut))?;
            let (_, e) = unsafe_tail(f)?;
            match role {
                Read => {
                    plain(input, e, &format!("&*(self.{data}() as *const {t})"))?;
                    input.set(e.span().byte_range(), format!("self.{field}.as_ref()"));
                }
                Write => plain(input, e, &format!("self.{field}.as_mut()"))?,
                Deref | DerefMut => {
                    let target = if role == Deref { Read } else { Write };
                    plain(input, e, &format!("self.0.{}()", roles.method(target)?))?;
                    ensure!(
                        body.calls.len() == 1 && roles.role(&body.calls[0].target)? == Some(target),
                        "unexpected dereference"
                    );
                }
                Leak => {
                    let (arg, ty) = argument(f)?;
                    plain(input, ty, "Self")?;
                    let Expr::Reference(r) = e else { bail!("missing owning borrow") };
                    let Expr::Unary(u) = &*r.expr else { bail!("missing owning raw pointer") };
                    let Expr::MethodCall(m) = &*u.expr else { bail!("missing pointer projection") };
                    let Expr::Field(ptr) = &*m.receiver else { bail!("missing manual drop wrapper") };
                    let base = input.at(ptr.base.span().byte_range())?;
                    let Expr::Call(constructor) = &*ptr.base else { bail!("expected manual drop") };
                    ensure!(constructor.args.len() == 1);
                    plain(input, constructor.args.first().unwrap(), &arg.to_string())?;
                    plain(input, e, &format!("&mut *{base}.0.{data}()"))?;
                    let replacement = format!(
                        "let __owned = {base}.0; ::core::slice::from_raw_parts_mut(__owned.{data}(), __owned.{words}().len())"
                    );
                    input.set(e.span().byte_range(), replacement);
                }
                _ => unreachable!(),
            }
        }
        Destroy => {
            let [Stmt::Local(l), Stmt::Expr(Expr::Unsafe(block), _)] = f.block.stmts.as_slice() else {
                bail!("nontrivial owner destruction")
            };
            let init = &l.init.as_ref().context("no deallocation layout")?.expr;
            let Expr::Call(layout) = &**init else { bail!("indirect layout") };
            ensure!(layout.args.len() == 1);
            plain(input, layout.args.first().unwrap(), "&**self")?;
            let [Stmt::Expr(Expr::Call(destroy), _), Stmt::Expr(Expr::MethodCall(free), _)] =
                block.block.stmts.as_slice()
            else {
                bail!("nontrivial drop sequence")
            };
            ensure!(destroy.args.len() == 1 && free.args.len() == 2);
            let dropped = destroy.args.first().unwrap();
            plain(input, dropped, &format!("self.0.{}()", roles.method(Write)?))?;
            plain(input, &free.receiver, "self.1")?;
            plain(input, free.args.first().unwrap(), &format!("self.0.{words}().cast()"))?;
            plain(input, free.args.last().unwrap(), input.at(l.pat.span().byte_range())?)?;
            let length = format!("self.0.{words}().len()");
            // A valid owned slice fits in isize::MAX bytes. Reconstruct
            // exactly that layout even for a zero-byte allocation.
            input.set(init.span().byte_range(), format!("::core::alloc::Layout::array::<{t}>({length}).unwrap()"));
            input.set(
                dropped.span().byte_range(),
                format!("::core::ptr::slice_from_raw_parts_mut(self.0.{data}(), {length})"),
            );
        }
        Construct => {}
    }
    Ok(())
}

#[derive(Default)]
struct Calls<'a>(BTreeMap<usize, &'a syn::ExprCall>);
impl<'a> Visit<'a> for Calls<'a> {
    fn visit_expr_call(&mut self, c: &'a syn::ExprCall) {
        if matches!(&*c.func, Expr::Path(_)) {
            self.0.insert(c.func.span().byte_range().start, c);
        }
        syn::visit::visit_expr_call(self, c)
    }
}
// Explicit uses of the owner are not a license to change all signatures.
// Outside the two internal returns only the actual slice constructor,
// raw transfer and leak may mention it. In particular, a C interface,
// a second owner sharing the pointer or an alias is not covered here.
fn signatures(
    input: &Input,
    family: &Family,
    file: &syn::File,
    bodies: &Bodies,
    roles: &Roles,
) -> Result<BTreeSet<usize>> {
    let mut allowed = BTreeSet::new();
    let position = |t: &Type| t.span().byte_range().start;
    let pointer = |at| matches!(input.sites.get(&at), Some(Site::Pointer));
    let slice = |at| matches!(input.sites.get(&at), Some(Site::Slice(_)));
    for item in &file.items {
        if let Item::Struct(s) = item
            && input.path == family.owner
            && s.span().byte_range().contains(&family.owner_at)
        {
            let at = position(&s.fields.iter().next().context("missing owner field")?.ty);
            ensure!(pointer(at), "unconfirmed owner pointer field");
            allowed.insert(at);
        }
        let Item::Impl(i) = item else { continue };
        let this = position(&i.self_ty);
        if input.path == family.pointer && pointer(this) {
            allowed.insert(this);
        }
        for method in &i.items {
            let ImplItem::Fn(f) = method else { continue };
            let Some((_, body)) = bodies.get(&input.path).and_then(|map| map.range(f.span().byte_range()).next())
            else {
                continue;
            };
            let role = roles.role(&body.key)?;
            if role == Some(Raw) {
                let [_, make] = body.calls.as_slice() else { bail!("missing raw constructor") };
                let (path, at) = site(&make.position)?;
                ensure!(
                    path == input.path && pointer(at) && roles.role(&make.target)? == Some(Initialize),
                    "unconfirmed inner pointer constructor"
                );
                allowed.insert(at);
            }
            let mut transfer = false;
            for call in &body.calls {
                if roles.role(&call.target)? == Some(Raw) {
                    ensure!(!transfer, "more than one raw transfer in an owner method");
                    transfer = true;
                }
            }
            if role != Some(Construct) && !transfer {
                continue;
            }
            ensure!(i.trait_.is_none() && f.sig.abi.is_none(), "owner escapes through a trait or ABI");
            let ReturnType::Type(_, ty) = &f.sig.output else { bail!("missing owner result") };
            let ret = if role == Some(Construct) {
                ensure!(input.path == family.owner && slice(this) && !transfer, "unexpected allocating impl");
                allowed.insert(this);
                let Type::Path(p) = &**ty else { bail!("indirect allocation result") };
                let syn::PathArguments::AngleBracketed(a) =
                    &p.path.segments.last().context("missing allocation result")?.arguments
                else {
                    bail!("unparameterized allocation result")
                };
                let Some(syn::GenericArgument::Type(owner)) = a.args.first() else { bail!("missing allocation type") };
                owner
            } else {
                ensure!(
                    f.sig.unsafety.is_some() && f.sig.receiver().is_some_and(|r| r.reference.is_none()),
                    "raw owner requires a consuming unsafe method"
                );
                ty.as_ref()
            };
            let at = position(ret);
            ensure!(slice(at), "unconfirmed owner result type");
            allowed.insert(at);
        }
    }
    Ok(allowed)
}
pub(super) fn project(unit: &mut Unit, family: &Family, bodies: &Bodies, roles: &Roles) -> Result<Checks> {
    let unit_is_provider = unit.inputs.contains_key(&family.owner);
    let mut result = Checks { roles: roles.clone(), transfers: BTreeMap::new(), calls: BTreeSet::new() };
    for input in unit.inputs.values_mut() {
        let syntax = syn::parse_file(&input.source)?;
        let mut calls = Calls::default();
        calls.visit_file(&syntax);
        let mut used = signatures(input, family, &syntax, bodies, roles)?;
        for body in bodies.get(&input.path).into_iter().flat_map(|b| b.values()) {
            for c in &body.calls {
                let Some(role @ (Construct | Raw | Leak)) = roles.role(&c.target)? else { continue };
                let (file, at) = site(&c.position)?;
                ensure!(
                    file == input.path && result.calls.insert(c.position.clone()) && used.insert(at),
                    "ambiguous owner call"
                );
                let call = calls.0.get(&at).context("owner use is not a direct call")?;
                let argument = input.sites.get(&at).context("unresolved owner type argument")?;
                match role {
                    Construct => ensure!(matches!(argument, Site::Slice(_)), "unresolved allocating element type"),
                    Leak => ensure!(matches!(argument, Site::Inferred) && c.args.starts_with('['), "non-slice leak"),
                    Raw => {
                        ensure!(unit_is_provider, "external raw owner transfer");
                        ensure!(
                            matches!(argument, Site::Slice(_)) && call.args.len() == 2 && c.args.starts_with('['),
                            "non-slice ownership transfer"
                        );
                        let arg = call.args.first().unwrap();
                        let Expr::Path(p) = arg else { bail!("indirect raw argument") };
                        let id = p.path.get_ident().context("indirect raw source")?;
                        let span = arg.span().byte_range();
                        let anchor = format!("{}:{}", file.display(), span.start);
                        input.set(span, format!("::core::ptr::NonNull::from({id})"));
                        result.transfers.insert(c.position.clone(), anchor);
                    }
                    _ => unreachable!(),
                }
            }
        }
        for (start, site) in std::mem::take(&mut input.sites) {
            match site {
                Site::Slice(r) => {
                    ensure!(
                        used.contains(&start),
                        "owner outside a checked slice call or return in {} at {start}",
                        input.relative.display()
                    );
                    let text = input.at(r.clone())?;
                    syn::parse_str::<syn::TypeSlice>(text)?;
                    ensure!(text.starts_with('[') && text.ends_with(']'), "nonliteral slice argument");
                    input.set(r.start..r.start + 1, "");
                    input.set(r.end - 1..r.end, "");
                }
                Site::Inferred => ensure!(used.contains(&start), "unresolved inferred owner"),
                Site::Other(r) => {
                    ensure!(input.path==family.owner && syntax.items.iter().any(|item|
                        matches!(item,Item::Impl(i) if i.self_ty.span().byte_range().start==start && i.generics.type_params().next().is_some_and(|p|
                            input.at(r.clone()).is_ok_and(|s|p.ident==s)))),"non-slice type argument outside a generic owner impl");
                }
                Site::Pointer => ensure!(used.contains(&start), "inner pointer escapes the owner implementation"),
                Site::Owner => {
                    ensure!(input.path == family.owner && start == family.owner_at, "unexpected owner")
                }
            }
        }
    }
    ensure!(result.transfers.len() == usize::from(unit_is_provider), "unexpected number of raw handoffs");
    Ok(result)
}
