//! Check every executable expression replaced by the selector lowering.
//! Trait and method identities come from the compiler. Syntax determines
//! which field supplied each endpoint, with no assumptions about names.
use anyhow::{Context, Result, bail, ensure};
use syn::{Expr, FnArg, ImplItem, ImplItemFn, ItemImpl, Member, Pat, Stmt, spanned::Spanned};

fn function(item: &ItemImpl) -> Result<&ImplItemFn> {
    ensure!(
        item.attrs.is_empty()
            && item.defaultness.is_none()
            && item.unsafety.is_none()
            && item.generics.lt_token.is_none()
            && item.generics.where_clause.is_none(),
        "conditional or generic selector impl"
    );
    let mut fns = item.items.iter().filter_map(|s| match s {
        ImplItem::Fn(f) => Some(f),
        _ => None,
    });
    let method = fns.next().context("missing selector method")?;
    ensure!(fns.next().is_none() && method.defaultness.is_none(), "multiple selector methods");
    Ok(method)
}

fn tail(f: &ImplItemFn) -> Result<&Expr> {
    let sig = &f.sig;
    ensure!(
        sig.unsafety.is_none()
            && sig.asyncness.is_none()
            && sig.constness.is_none()
            && sig.abi.is_none()
            && sig.variadic.is_none()
            && sig.generics.lt_token.is_none()
            && sig.generics.where_clause.is_none()
            && f.attrs.iter().all(|a| a.path().is_ident("inline") || a.path().is_ident("doc")),
        "nonstandard selector method"
    );
    let [Stmt::Expr(e, None)] = f.block.stmts.as_slice() else { bail!("selector has extra statements") };
    Ok(e)
}

fn param(arg: &FnArg) -> Result<&syn::Ident> {
    let FnArg::Typed(t) = arg else { bail!("expected a selector argument") };
    let Pat::Ident(binding) = &*t.pat else { bail!("expected a plain selector parameter") };
    ensure!(
        t.attrs.is_empty()
            && binding.attrs.is_empty()
            && binding.by_ref.is_none()
            && binding.mutability.is_none()
            && binding.subpat.is_none(),
        "nonstandard selector binding"
    );
    Ok(&binding.ident)
}

fn receiver(arg: &FnArg, mutable: bool) -> Result<()> {
    let FnArg::Receiver(r) = arg else { bail!("expected a selector receiver") };
    ensure!(
        r.attrs.is_empty() && r.colon_token.is_none() && r.reference.is_some() && r.mutability.is_some() == mutable,
        "nonstandard selector receiver"
    );
    Ok(())
}

fn variable(e: &Expr, name: &str) -> bool {
    matches!(e, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(name))
}

fn field(e: &Expr, name: &str) -> Result<String> {
    let Expr::Field(f) = e else { bail!("computed range endpoint") };
    ensure!(f.attrs.is_empty() && variable(&f.base, name), "unexpected endpoint receiver");
    let Member::Named(id) = &f.member else { bail!("expected a named endpoint") };
    Ok(id.to_string())
}

pub struct Endpoints {
    pub start: String,
    pub end: String,
}

fn endpoints(e: &Expr, owner: &str) -> Result<Endpoints> {
    match e {
        Expr::Range(r) if r.attrs.is_empty() && matches!(r.limits, syn::RangeLimits::HalfOpen(_)) => Ok(Endpoints {
            start: field(r.start.as_deref().context("missing start")?, owner)?,
            end: field(r.end.as_deref().context("missing end")?, owner)?,
        }),
        Expr::Struct(s) if s.attrs.is_empty() && s.rest.is_none() && s.fields.len() == 2 => {
            let read = |name: &str| {
                let f = s
                    .fields
                    .iter()
                    .find(|f| matches!(&f.member, Member::Named(id) if id == name))
                    .context("missing range endpoint")?;
                ensure!(f.attrs.is_empty(), "conditional endpoint");
                field(&f.expr, owner)
            };
            Ok(Endpoints { start: read("start")?, end: read("end")? })
        }
        _ => bail!("range conversion is not a pair of field projections"),
    }
}

pub fn conversion(f: &ImplItemFn, via: Option<&ItemImpl>) -> Result<Endpoints> {
    let sig = &f.sig;
    ensure!(sig.inputs.len() == 1, "expected a nullary range method");
    receiver(&sig.inputs[0], false)?;
    let e = tail(f)?;
    let Some(i) = via else { return endpoints(e, "self") };
    let Expr::Call(call) = e else { bail!("expected a call to From::from") };
    ensure!(
        call.attrs.is_empty()
            && matches!(&*call.func,Expr::Path(path) if path.attrs.is_empty())
            && call.args.len() == 1
            && matches!(&call.args[0],Expr::Unary(d)
            if d.attrs.is_empty() && matches!(d.op,syn::UnOp::Deref(_)) && variable(&d.expr,"self")),
        "expected From::from on the original selector"
    );
    let from = function(i)?;
    ensure!(i.items.len() == 1 && from.sig.ident == "from" && from.sig.inputs.len() == 1, "unexpected From impl");
    endpoints(tail(from)?, &param(&from.sig.inputs[0])?.to_string())
}

// The original implementation must do exactly one checked access. Keep
// explicit inlining attributes on both target trait methods.
pub fn wrapper(text: &str, i: &ItemImpl, mutable: bool, method: &syn::Ident) -> Result<String> {
    let f = function(i)?;
    let op = if mutable { "index_mut" } else { "index" };
    ensure!(f.sig.ident == op && f.sig.inputs.len() == 2, "unexpected index signature");
    if mutable {
        ensure!(i.items.len() == 1, "unexpected IndexMut items");
    } else {
        ensure!(
            i.items.len() == 2
                && i.items.iter().any(|p| matches!(p,ImplItem::Type(t)
            if t.ident=="Output" && t.attrs.is_empty())),
            "unexpected Index items"
        );
    }
    receiver(&f.sig.inputs[0], mutable)?;
    let index = param(&f.sig.inputs[1])?;
    let Expr::Reference(borrow) = tail(f)? else { bail!("expected a borrowed subslice") };
    let Expr::Index(access) = &*borrow.expr else { bail!("expected one slice access") };
    let Expr::MethodCall(call) = &*access.index else { bail!("expected an index conversion") };
    ensure!(
        borrow.attrs.is_empty()
            && borrow.mutability.is_some() == mutable
            && access.attrs.is_empty()
            && variable(&access.expr, "self")
            && call.attrs.is_empty()
            && call.args.is_empty()
            && call.turbofish.is_none()
            && call.method == *method
            && variable(&call.receiver, &index.to_string()),
        "unexpected selector forwarding"
    );
    ensure!(f.attrs.iter().all(|a| a.path().is_ident("inline")), "unsupported attribute on replaced index method");
    Ok(f.attrs.iter().map(|a| format!("{}\n", &text[a.span().byte_range()])).collect())
}
