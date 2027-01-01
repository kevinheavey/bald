//! A Vec-like owner's Index<I> and IndexMut<I> can both delegate to a
//! slice. Move I to an inherent method for the checked Rust form. Only
//! after comparing MIR, give Rattle's SliceIndex the receiver lifetime.
use super::*;
use std::ops::Range;
use syn::{
    Expr, FnArg, GenericArgument, GenericParam, ImplItem, ItemImpl, PathArguments, Type, TypeParamBound,
    spanned::Spanned, visit::Visit,
};

type Edits = Vec<(Range<usize>, String)>;

fn only_type(path: &syn::Path) -> Result<&Type> {
    let Some(segment) = path.segments.last() else { bail!("missing slice trait") };
    let PathArguments::AngleBracketed(args) = &segment.arguments else { bail!("missing slice argument") };
    let Some(GenericArgument::Type(t)) = args.args.first() else { bail!("expected slice type") };
    ensure!(args.args.len() == 1, "extra slice arguments");
    Ok(t)
}

fn input<'a>(param: &'a syn::TypeParam, file: &Path, known: &BTreeSet<Site>) -> Result<&'a Type> {
    let Some(TypeParamBound::Trait(bound)) = param.bounds.first() else { bail!("missing SliceIndex bound") };
    let r = bound.path.span().byte_range();
    ensure!(
        param.attrs.is_empty()
            && param.default.is_none()
            && param.bounds.len() == 1
            && bound.lifetimes.is_none()
            && bound.paren_token.is_none()
            && matches!(bound.modifier, syn::TraitBoundModifier::None)
            && known.contains(&(file.to_owned(), r.start, r.end)),
        "unverified SliceIndex parameter"
    );
    let element = only_type(&bound.path)?;
    ensure!(matches!(element, Type::Slice(_)), "expected slice input");
    Ok(element)
}

fn path_is(t: &Type, name: &syn::Ident) -> bool {
    matches!(t,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

fn projected(t: &Type, receiver: &str) -> bool {
    let Type::Path(p) = t else { return false };
    let parts = &p.path.segments;
    p.qself.is_none()
        && p.path.leading_colon.is_none()
        && parts.len() == 2
        && parts[0].ident == receiver
        && parts[1].ident == "Output"
        && parts.iter().all(|s| s.arguments.is_none())
}

fn operands(method: &syn::ImplItemFn, param: &syn::Ident, mutable: bool) -> Result<(&'static str, Range<usize>)> {
    let mut inputs = method.sig.inputs.iter();
    let Some(FnArg::Receiver(self_arg)) = inputs.next() else { bail!("missing slice receiver") };
    let Some(FnArg::Typed(arg)) = inputs.next() else { bail!("missing slice index") };
    let syn::Pat::Ident(binding) = &*arg.pat else { bail!("unsupported slice binding") };
    ensure!(
        inputs.next().is_none()
            && self_arg.reference.as_ref().is_some_and(|(_, lt)| lt.is_none())
            && self_arg.colon_token.is_none()
            && self_arg.mutability.is_some() == mutable
            && self_arg.attrs.is_empty()
            && arg.attrs.is_empty()
            && binding.attrs.is_empty()
            && binding.by_ref.is_none()
            && binding.mutability.is_none()
            && binding.subpat.is_none()
            && path_is(&arg.ty, param),
        "unexpected slice arguments"
    );
    let [syn::Stmt::Expr(Expr::Call(call), None)] = method.block.stmts.as_slice() else {
        bail!("nontrivial slice accessor")
    };
    ensure!(
        call.attrs.is_empty()
            && matches!(&*call.func,Expr::Path(p) if p.attrs.is_empty())
            && call.args.len() == 2
            && matches!(&call.args[1],Expr::Path(p) if p.attrs.is_empty() && p.path.is_ident(&binding.ident)),
        "slice accessor must delegate the unmodified index and receiver"
    );
    let view = &call.args[0];
    let is_self = |s: &Expr| matches!(s,Expr::Path(p) if p.attrs.is_empty() && p.path.is_ident("self"));
    let valid = match view {
        Expr::Reference(slice) => {
            let deref =
                |expr: &Expr| matches!(expr,Expr::Unary(d) if d.attrs.is_empty() && matches!(d.op,syn::UnOp::Deref(_)));
            let Expr::Unary(first) = &*slice.expr else { bail!("missing slice dereference") };
            let Expr::Unary(second) = &*first.expr else { bail!("missing receiver dereference") };
            slice.mutability.is_some() == mutable
                && slice.attrs.is_empty()
                && deref(&slice.expr)
                && deref(&first.expr)
                && is_self(&second.expr)
        }
        Expr::MethodCall(method) => {
            method.attrs.is_empty() && method.turbofish.is_none() && method.args.is_empty() && is_self(&method.receiver)
        }
        _ => false,
    };
    ensure!(valid, "slice accessor must delegate the unmodified index and receiver");
    Ok((if mutable { "mut " } else { "" }, view.span().byte_range()))
}

// For "where [T]: Index<I>" keep the exact original predicate and
// projection on the Rust control. Require the selector to support the
// standard SliceIndex operation too. The latter bound must also hold
// for every rewritten call, including calls in downstream units.
fn where_input<'a>(
    file: &Path,
    imp: &'a ItemImpl,
    p: &syn::TypeParam,
    site: &Site,
    edits: &mut Edits,
    text: &str,
) -> Result<(&'a Type, &'a syn::WherePredicate)> {
    let clause = imp.generics.where_clause.as_ref().context("missing resolved slice predicate")?;
    ensure!(p.bounds.is_empty() && p.default.is_none() && p.attrs.is_empty(), "additional selector restrictions");
    for pair in clause.predicates.pairs() {
        let pred = *pair.value();
        let syn::WherePredicate::Type(bound) = pred else { continue };
        let Some(TypeParamBound::Trait(tr)) = bound.bounds.first() else { continue };
        let range = tr.path.span().byte_range();
        if *site != (file.to_owned(), range.start, range.end) {
            continue;
        }
        ensure!(
            matches!(bound.bounded_ty, Type::Slice(_))
                && bound.lifetimes.is_none()
                && bound.bounds.len() == 1
                && tr.lifetimes.is_none()
                && tr.paren_token.is_none()
                && matches!(tr.modifier, syn::TraitBoundModifier::None)
                && path_is(only_type(&tr.path)?, &p.ident),
            "unsupported resolved slice predicate"
        );
        let cut = if clause.predicates.len() == 1 {
            clause.span().byte_range()
        } else {
            let mut cut = pred.span().byte_range();
            if let Some(comma) = pair.punct() {
                cut.end = comma.span().byte_range().end
            }
            cut
        };
        edits.push((cut.clone(), edit::blank(&text[cut])));
        return Ok((&bound.bounded_ty, pred));
    }
    bail!("unmatched slice delegation predicate")
}

fn slice_output(ty: &Type, p: &syn::Ident, element: &Type, text: &str) -> bool {
    let Type::Path(t) = ty else { return false };
    let Some(q) = &t.qself else { return false };
    let mut path = t.path.clone();
    let Some(last) = path.segments.pop() else { return false };
    path.segments.pop_punct();
    q.as_token.is_some()
        && q.position == path.segments.len()
        && text[q.ty.span().byte_range()] == text[element.span().byte_range()]
        && last.value().ident == "Output"
        && last.value().arguments.is_none()
        && only_type(&path).is_ok_and(|selector| path_is(selector, p))
}

pub(super) fn declaration(
    file: &Path,
    text: &str,
    imp: &ItemImpl,
    op: &str,
    known: &BTreeSet<Site>,
    slice_predicate: Option<&Site>,
    edits: &mut Edits,
) -> Result<(String, String)> {
    ensure!(
        imp.attrs.iter().all(|a| a.path().is_ident("doc"))
            && imp.unsafety.is_none()
            && imp.defaultness.is_none()
            && imp.generics.where_clause.is_some() == slice_predicate.is_some()
            && imp.generics.params.len() >= 2,
        "unsupported delegated slice impl"
    );
    let (_, path, token) = imp.trait_.as_ref().context("missing index trait")?;
    let selector = only_type(path)?;
    let args = &imp.generics.params;
    let (i, p) = args
        .iter()
        .enumerate()
        .find_map(|(i, p)| match p {
            GenericParam::Type(p) if path_is(selector, &p.ident) => Some((i, p)),
            _ => None,
        })
        .context("unbound slice index")?;
    let (element, predicate) = if let Some(site) = slice_predicate {
        let (ty, pred) = where_input(file, imp, p, site, edits, text)?;
        (ty, Some(pred))
    } else {
        (input(p, file, known)?, None)
    };
    let mutable = op == "index_mut";
    let f = match imp.items.as_slice() {
        [ImplItem::Type(ty), ImplItem::Fn(f)] if !mutable => {
            ensure!(
                ty.ident == "Output"
                    && ty.attrs.is_empty()
                    && if predicate.is_some() {
                        slice_output(&ty.ty, &p.ident, element, text)
                    } else {
                        projected(&ty.ty, &p.ident.to_string())
                    },
                "unsupported delegated slice output"
            );
            let r = ty.span().byte_range();
            edits.push((r.clone(), edit::blank(&text[r])));
            f
        }
        [ImplItem::Fn(f)] if mutable => f,
        _ => bail!("unexpected delegated slice items"),
    };
    ensure!(
        f.sig.ident == op
            && f.sig.generics.params.is_empty()
            && f.sig.generics.where_clause.is_none()
            && f.attrs.iter().all(|a| a.path().is_ident("inline") || a.path().is_ident("doc")),
        "unexpected slice accessor"
    );
    operands(f, &p.ident, mutable).context("invalid slice accessor")?;
    let syn::ReturnType::Type(_, ty) = &f.sig.output else { bail!("missing index output") };
    let Type::Reference(borrow) = &**ty else { bail!("unborrowed index output") };
    ensure!(
        borrow.lifetime.is_none() && borrow.mutability.is_some() == mutable && projected(&borrow.elem, "Self"),
        "unexpected Index result"
    );
    let span = path.span().byte_range().start..token.span.byte_range().end;
    edits.push((span.clone(), edit::blank(&text[span])));
    let formal = p.span().byte_range();
    let remove = if i + 1 < args.len() {
        formal.start..args[i + 1].span().byte_range().start
    } else {
        args[i - 1].span().byte_range().end..formal.end
    };
    edits.push((remove.clone(), edit::blank(&text[remove])));
    let visibility = f.sig.fn_token.span.byte_range().start;
    edits.push((visibility..visibility, "#[track_caller] pub ".into()));
    let (parameter, output) = if let Some(pred) = predicate {
        let elem = &text[element.span().byte_range()];
        let at = ty.span().byte_range().end;
        edits.push((at..at, format!(" where {}", &text[pred.span().byte_range()])));
        (
            format!("{}: ::core::slice::SliceIndex<{elem}>", p.ident),
            format!("<{elem} as ::core::ops::Index<{}>>::Output", p.ident),
        )
    } else {
        (text[formal].to_owned(), format!("{}::Output", p.ident))
    };
    edits.push((f.sig.ident.span().byte_range(), format!("{PREFIX}{op}<{parameter}>")));
    edits.push((borrow.elem.span().byte_range(), output));
    Ok((text[imp.self_ty.span().byte_range()].into(), text[element.span().byte_range()].into()))
}

#[derive(Default)]
struct Methods<'a>(Vec<&'a syn::ImplItemFn>);
impl<'a> Visit<'a> for Methods<'a> {
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        if matches!(f.sig.ident.to_string().as_str(), "__bald_row_index" | "__bald_row_index_mut")
            && !f.sig.generics.params.is_empty()
        {
            self.0.push(f);
        }
        syn::visit::visit_impl_item_fn(self, f);
    }
}

pub(super) fn render(src: &Path, known: &BTreeSet<Site>, count: usize) -> Result<Vec<Value>> {
    ensure!(known.len() == count, "unaccounted SliceIndex bounds alongside delegated indexing");
    let mut changes = BTreeMap::<_, Edits>::new();
    let mut rendered = 0;
    for file in known.iter().map(|(f, _, _)| f).collect::<BTreeSet<_>>() {
        let text = fs::read_to_string(file)?;
        ensure!(!text.contains("'__rt_borrow"), "slice lifetime collision");
        let syntax = syn::parse_file(&text)?;
        let mut methods = Methods::default();
        methods.visit_file(&syntax);
        let edits = changes.entry(file.clone()).or_default();
        for f in methods.0 {
            let Some(GenericParam::Type(p)) = f.sig.generics.params.first() else { bail!("missing index parameter") };
            let slice = input(p, file, known)?;
            let mutable = f.sig.ident == "__bald_row_index_mut";
            let (qualifier, view) = operands(f, &p.ident, mutable)?;
            let receiver = &text[view];
            let src_ty = &text[slice.span().byte_range()];
            let FnArg::Typed(arg) = &f.sig.inputs[1] else { bail!("missing slice selector") };
            let syn::Pat::Ident(binding) = &*arg.pat else { bail!("missing selector binding") };
            let name = &binding.ident;
            let op = if mutable { "get_mut" } else { "get" };
            // The slice still borrows from self. SliceIndex now carries
            // the borrow in its input and Output is itself a reference.
            let sig = format!(
                "{}<'__rt_borrow, {}: ::core::slice::SliceIndex<&'__rt_borrow {qualifier}{src_ty}>>(&'__rt_borrow {qualifier}self, {name}: {}) -> {}::Output",
                f.sig.ident, p.ident, p.ident, p.ident
            );
            edits.push((f.sig.ident.span().byte_range().start..f.sig.span().byte_range().end, sig));
            let body =
                format!("{{ ({receiver}).{op}({name}).expect(\"range out of bounds, or not on a char boundary\") }}");
            edits.push((f.block.span().byte_range(), body));
            rendered += 1;
        }
    }
    ensure!(rendered == count, "missing Rattle slice method");
    edit::replace(src, changes)
}
