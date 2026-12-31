//! Edit only the enum, its direct Deref impl, the signatures naming it
//! and the rustc-selected calls. In particular, do not copy the parser or
//! replace its callback with eager conversion.
use super::*;
use std::ops::Range;
use syn::{
    Expr, GenericArgument as Arg, GenericParam as Param, ImplItem, Item, Type, TypeParamBound as Bound, WherePredicate,
    spanned::Spanned, visit::Visit,
};

type Edit = (Range<usize>, String);

fn plain(t: &Type, id: &syn::Ident) -> bool {
    matches!(t,Type::Path(p) if p.qself.is_none()&&p.path.is_ident(id))
}
fn type_name(t: &Type) -> Option<&syn::Ident> {
    let Type::Path(p) = t else { return None };
    p.qself.is_none().then(|| p.path.get_ident()).flatten()
}
fn direct<'a>(t: &'a Type, ident: &syn::Ident) -> Option<&'a syn::Lifetime> {
    let Type::Reference(r) = t else { return None };
    if r.mutability.is_some() || !plain(&r.elem, ident) {
        return None;
    }
    r.lifetime.as_ref()
}

fn sized(p: &syn::PredicateType, t: &syn::Ident) -> Option<Range<usize>> {
    if p.lifetimes.is_some() || !plain(&p.bounded_ty, t) {
        return None;
    }
    let mut result = None;
    for bound in &p.bounds {
        match bound {
            Bound::Lifetime(_) => (),
            Bound::Trait(tr)
                if tr.path.is_ident("Sized")
                    && tr.lifetimes.is_none()
                    && tr.paren_token.is_none()
                    && matches!(tr.modifier, syn::TraitBoundModifier::Maybe(_)) =>
            {
                if result.replace(tr.span().byte_range()).is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
    result
}
fn parameter(p: &Param) -> Result<&syn::Ident> {
    let Param::Type(t) = p else { bail!("expected a type parameter") };
    ensure!(t.attrs.is_empty() && t.bounds.is_empty() && t.default.is_none(), "unexpected inline type constraints");
    Ok(&t.ident)
}
fn lifetime(p: &Param) -> Result<&syn::Lifetime> {
    let Param::Lifetime(t) = p else { bail!("expected a lifetime") };
    ensure!(t.attrs.is_empty() && t.bounds.is_empty(), "constrained borrow");
    Ok(&t.lifetime)
}
fn parameters(g: &syn::Generics) -> Result<(&syn::Lifetime, &syn::Lifetime, &syn::Ident)> {
    let params = g.params.iter().collect::<Vec<_>>();
    let &[a, b, t] = params.as_slice() else { bail!("expected two lifetimes and a pointee") };
    let pointee = parameter(t)?;
    let clause = g.where_clause.as_ref().context("missing pointee bound")?;
    let Some(WherePredicate::Type(p)) = clause.predicates.first() else { bail!("missing type bound") };
    ensure!(
        clause.predicates.len() == 1
            && sized(p, pointee).is_some()
            && p.bounds.iter().any(|b| matches!(b,Bound::Lifetime(l) if l.ident=="static")),
        "unsupported constraints on borrowed enum"
    );
    Ok((lifetime(a)?, lifetime(b)?, pointee))
}

fn declaration(item: &syn::ItemEnum, edits: &mut Vec<Edit>) -> Result<([String; 2], String)> {
    ensure!(
        item.variants.len() == 2 && item.attrs.iter().all(|a| a.path().is_ident("doc")),
        "expected two ordinary variants"
    );
    let (a, b, pointee) = parameters(&item.generics)?;
    let start = item.generics.lt_token.context("no enum arguments")?.span.byte_range().start;
    let end = item.generics.where_clause.as_ref().unwrap().span().byte_range().end;
    edits.push((start..end, format!("<{}, {}>", PARAMS[0], PARAMS[1])));
    let mut variants = [String::new(), String::new()];
    for (i, (v, lt)) in item.variants.iter().zip([a, b]).enumerate() {
        let syn::Fields::Unnamed(fields) = &v.fields else { bail!("expected tuple variants") };
        let field = fields.unnamed.first().context("fieldless variant")?;
        ensure!(
            v.attrs.is_empty()
                && v.discriminant.is_none()
                && fields.unnamed.len() == 1
                && field.attrs.is_empty()
                && direct(&field.ty, pointee) == Some(lt),
            "each variant needs its own direct shared lifetime"
        );
        variants[i] = v.ident.to_string();
        edits.push((field.ty.span().byte_range(), PARAMS[i].into()));
    }
    Ok((variants, pointee.to_string()))
}

fn simple_body(f: &syn::ImplItemFn, data: &syn::Ident, variants: &[String; 2]) -> Result<()> {
    let [syn::Stmt::Expr(Expr::Match(m), None)] = f.block.stmts.as_slice() else {
        bail!("expected a direct dereference match")
    };
    let Expr::Unary(deref) = &*m.expr else { bail!("expected *self") };
    ensure!(
        matches!(deref.op, syn::UnOp::Deref(_))
            && matches!(&*deref.expr,Expr::Path(path) if path.path.is_ident("self"))
            && m.arms.len() == 2
            && m.attrs.is_empty()
            && f.sig.ident == "deref"
            && f.attrs.iter().all(|a| a.path().is_ident("inline")),
        "expected a two-arm Deref implementation"
    );
    for (arm, variant) in m.arms.iter().zip(variants) {
        let syn::Pat::TupleStruct(pat) = &arm.pat else { bail!("expected one variant binding") };
        let Some(syn::Pat::Ident(id)) = pat.elems.first() else { bail!("missing variant binding") };
        ensure!(
            arm.attrs.is_empty()
                && arm.guard.is_none()
                && pat.elems.len() == 1
                && id.by_ref.is_none()
                && id.subpat.is_none()
                && pat.path.segments.len() == 2
                && pat.path.segments[0].ident == *data
                && pat.path.segments[1].ident == variant
                && matches!(&*arm.body,Expr::Path(path) if path.path.is_ident(&id.ident)),
            "Deref must return each stored reference unchanged"
        );
    }
    Ok(())
}

fn deref(
    text: &str,
    imp: &syn::ItemImpl,
    item: &syn::ItemEnum,
    variants: &[String; 2],
    edits: &mut Vec<Edit>,
) -> Result<String> {
    let (a, b, t) = parameters(&imp.generics)?;
    let (_, tr, _) = imp.trait_.as_ref().context("missing Deref trait")?;
    let [ImplItem::Type(target), ImplItem::Fn(f)] = imp.items.as_slice() else {
        bail!("expected only Target and deref")
    };
    ensure!(
        imp.attrs.is_empty()
            && imp.unsafety.is_none()
            && imp.defaultness.is_none()
            && tr.is_ident("Deref")
            && target.ident == "Target"
            && target.attrs.is_empty()
            && plain(&target.ty, t),
        "unexpected Deref header"
    );
    simple_body(f, &item.ident, variants)?;
    let Type::Path(path) = &*imp.self_ty else { bail!("expected enum receiver") };
    let (one, two, arg) = arguments(path, &item.ident).context("unexpected enum argument")?;
    ensure!(one == a && two == b && plain(arg, t), "reordered Deref parameters");
    let header = imp.generics.lt_token.unwrap().span.byte_range().start
        ..imp.generics.where_clause.as_ref().unwrap().span().byte_range().end;
    let make = |leaf: &str| format!("<{a}, {b}> Deref for {}<&{a} {leaf}, &{b} {leaf}>", item.ident);
    let ty = target.ty.span().byte_range();
    let rest = &text[header.end..ty.start];
    let tail = &text[ty.end..imp.brace_token.span.close().byte_range().end];
    let second = format!("\nimpl{}{rest}{}{tail}\n", make(TYPES[1]), TYPES[1]);
    edits.push((header, make(TYPES[0])));
    edits.push((ty, TYPES[0].into()));
    Ok(second)
}

// The producer chooses a reference type at a lifetime provided by the
// callback's caller. Replacing it with a single fixed lifetime would
// allow the result to outlive the buffer.
fn producer(f: &syn::ImplItemFn, edits: &mut Vec<Edit>) -> Result<String> {
    let sig = &f.sig;
    ensure!(
        matches!(f.vis, syn::Visibility::Inherited)
            && sig.constness.is_none()
            && sig.abi.is_none()
            && sig.unsafety.is_none()
            && sig.asyncness.is_none()
            && f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline")),
        "unsupported producer"
    );
    let params = sig.generics.params.iter().collect::<Vec<_>>();
    let &[lt, t, callback] = params.as_slice() else { bail!("expected a lifetime, pointee and callback") };
    let lt = lifetime(lt)?;
    let (t, callback) = (parameter(t)?, parameter(callback)?);
    let clause = sig.generics.where_clause.as_ref().context("missing callback bounds")?;
    let preds = clause.predicates.iter().collect::<Vec<_>>();
    let &[syn::WherePredicate::Type(first), syn::WherePredicate::Type(second)] = preds.as_slice() else {
        bail!("unexpected producer constraints")
    };
    let span = sized(first, t).context("missing unsized pointee bound")?;
    ensure!(
        first.bounds.iter().any(|b| matches!(b,Bound::Lifetime(l) if l==lt))
            && plain(&second.bounded_ty, callback)
            && second.lifetimes.is_none()
            && second.bounds.len() == 1,
        "unexpected producer lifetime or callback"
    );
    let Some(Bound::Trait(tr)) = second.bounds.first() else { bail!("expected a callback bound") };
    let bound = tr.lifetimes.as_ref().context("missing higher-ranked lifetime")?;
    let fresh = lifetime(bound.lifetimes.first().context("missing callback lifetime")?)?;
    let call = tr.path.segments.last().context("missing callable")?;
    ensure!(
        bound.lifetimes.len() == 1 && call.ident == "FnOnce" && tr.paren_token.is_none(),
        "expected one bound lifetime on FnOnce"
    );
    let syn::PathArguments::Parenthesized(args) = &call.arguments else { bail!("expected function syntax") };
    let syn::ReturnType::Type(_, output) = &args.output else { bail!("missing callback output") };
    let Type::Path(outer) = &**output else { bail!("expected a result type") };
    let syn::PathArguments::AngleBracketed(types) = &outer.path.segments.last().unwrap().arguments else {
        bail!("expected result parameters")
    };
    let Some(Arg::Type(result)) = types.args.first() else { bail!("expected returned borrow") };
    ensure!(direct(result, t) == Some(fresh), "callback did not return its own borrow");
    edits.push((span, TRAIT.into()));
    edits.push((result.span().byte_range(), format!("{t}::Borrow<{fresh}>")));
    Ok(t.to_string())
}

fn arguments<'a>(path: &'a syn::TypePath, id: &syn::Ident) -> Option<(&'a syn::Lifetime, &'a syn::Lifetime, &'a Type)> {
    let seg = path.path.segments.last()?;
    if path.qself.is_some() || seg.ident != *id || path.path.segments.len() != 1 {
        return None;
    }
    let syn::PathArguments::AngleBracketed(angle) = &seg.arguments else { return None };
    let args = angle.args.iter().collect::<Vec<_>>();
    let &[Arg::Lifetime(a), Arg::Lifetime(b), Arg::Type(t)] = args.as_slice() else { return None };
    Some((a, b, t))
}

#[derive(Default)]
struct Uses<'a> {
    types: Vec<&'a syn::TypePath>,
    calls: BTreeMap<usize, &'a syn::ExprMethodCall>,
}
impl<'a> Visit<'a> for Uses<'a> {
    fn visit_type_path(&mut self, path: &'a syn::TypePath) {
        self.types.push(path);
        syn::visit::visit_type_path(self, path)
    }
    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        self.calls.insert(call.method.span().byte_range().start, call);
        syn::visit::visit_expr_method_call(self, call)
    }
}

fn concrete(ty: &Type) -> Option<&'static str> {
    match ty {
        Type::Path(p) if p.qself.is_none() && p.path.is_ident("str") => Some("str"),
        Type::Slice(s) if type_name(&s.elem).is_some_and(|id| id == "u8") => Some("[u8]"),
        _ => None,
    }
}
fn references(
    file: &syn::File,
    plan: &Plan,
    item: &syn::ItemEnum,
    imp: &syn::ItemImpl,
    func: &syn::ImplItemFn,
    parameter: &str,
    edits: &mut Vec<Edit>,
) -> Result<()> {
    let mut uses = Uses::default();
    uses.visit_file(file);
    let excluded = imp.self_ty.span().byte_range();
    let signature = func.sig.span().byte_range();
    let mut generic = 0;
    for path in uses.types {
        if path.span().byte_range() == excluded {
            continue;
        }
        let Some((a, b, t)) = arguments(path, &item.ident) else { continue };
        let kind = if let Some(tag) = concrete(t) {
            format!("&{a} {tag}, &{b} {tag}")
        } else {
            ensure!(
                signature.contains(&path.span().byte_range().start) && type_name(t).is_some_and(|id| id == parameter),
                "unknown generic use of a borrowed enum"
            );
            generic += 1;
            format!("{parameter}::Borrow<{a}>, {parameter}::Borrow<{b}>")
        };
        edits.push((a.span().byte_range().start..t.span().byte_range().end, kind));
    }
    ensure!(generic == 1, "expected one generic output");
    for (at, call) in &plan.calls {
        let expr = uses.calls.get(at).context("missing direct producer call")?;
        ensure!(expr.method == func.sig.ident && expr.turbofish.is_none(), "indirect producer call");
        let end = expr.method.span().byte_range().end;
        edits.push((end..end, format!("::<&'static {}, _>", call.kind)));
    }
    Ok(())
}

// Only the type argument is static. Both implementations return a
// reference at the new lifetime, with no allocation or lifetime cast.
fn witnesses() -> String {
    let mut text = format!("\ntrait {TRAIT} {{ type Borrow<'a>; }}\n");
    for tag in TYPES {
        text.push_str(&format!("impl {TRAIT} for &'static {tag} {{ type Borrow<'a> = &'a {tag}; }}\n"));
    }
    text
}

fn rewrite(text: &str, plan: &Plan, mut edits: Vec<Edit>) -> Result<(String, Plan)> {
    edits.sort_by_key(|(r, _)| r.start);
    let (mut out, mut cursor) = (String::new(), 0);
    let mut offsets = BTreeMap::new();
    for (span, replacement) in edits {
        out.push_str(text.get(cursor..span.start).context("overlapping borrow edits")?);
        let old = text.get(span.clone()).context("invalid borrow span")?;
        ensure!(!old.contains("/*") && !old.contains("//"), "comments in a rewritten signature");
        out.push_str(&replacement);
        for _ in old.matches('\n') {
            out.push('\n');
        }
        cursor = span.end;
        offsets.insert(cursor, out.len());
    }
    out.push_str(&text[cursor..]);
    let shift = |pos| offsets.range(..=pos).next_back().map_or(pos, |(&k, &m)| pos - k + m);
    let mut expected = plan.clone();
    expected.calls = plan.calls.iter().map(|(&k, v)| (shift(k), v.clone())).collect();
    expected.method_at = shift(plan.method_at);
    expected.data_at = shift(plan.data_at);
    Ok((out, expected))
}

pub(super) fn edit(text: &str, plan: &Plan) -> Result<(String, Plan, Names)> {
    ensure!(PARAMS.into_iter().chain([TRAIT]).all(|s| !text.contains(s)), "borrow helper name collision");
    let tree = syn::parse_file(text)?;
    let mut actor = None;
    let mut consumer = None;
    let mut value = None;
    for i in &tree.items {
        match i {
            Item::Enum(item)
                if item.ident.span().byte_range().start == plan.data_at && item.ident == leaf(&plan.data) =>
            {
                value = Some(item)
            }
            Item::Impl(imp)
                if imp.trait_.is_some()
                    && matches!(&*imp.self_ty,Type::Path(p) if p.path.segments.last().is_some_and(|s|s.ident==leaf(&plan.data))) =>
            {
                ensure!(consumer.replace(imp).is_none(), "multiple enum implementations");
            }
            Item::Impl(imp) if imp.trait_.is_none() => {
                for f in &imp.items {
                    if let ImplItem::Fn(f) = f
                        && f.sig.ident.span().byte_range().start == plan.method_at
                        && f.sig.ident == leaf(&plan.method)
                    {
                        actor = Some(f);
                    }
                }
            }
            _ => (),
        }
    }
    let item = value.context("expected a top-level borrowed enum")?;
    let imp = consumer.context("missing borrowed enum implementation")?;
    let f = actor.context("missing generic producer")?;
    let mut edits = vec![];
    let (variants, payload) = declaration(item, &mut edits)?;
    let extra = deref(text, imp, item, &variants, &mut edits)?;
    let parameter = producer(f, &mut edits)?;
    references(&tree, plan, item, imp, f, &parameter, &mut edits)?;
    let (mut out, expected) = rewrite(text, plan, edits)?;
    out.push_str(&extra);
    out.push_str(&witnesses());
    syn::parse_file(&out)?;
    let (_, _, deref) = parameters(&imp.generics)?;
    Ok((out, expected, Names { variants, payload, deref: deref.to_string(), parameter }))
}
