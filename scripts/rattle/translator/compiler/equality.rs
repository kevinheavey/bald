//! Distinguish a shared equality delegate from two independently chosen
//! predicates. Require a direct local function and the same two arguments.
use super::{DefKind, ExprKind, Res, TyCtxt, location, ty};
use hir::def_id::DefId;

// Check parameter identity in HIR, before any optimization. The only extra
// operation permitted in the borrowed form is removing the outer reference
// to str or a byte slice. Neither argument can go through an overloaded deref.
pub(super) fn delegate(tcx: TyCtxt<'_>, imp: DefId, reverse: bool, borrowed: bool) -> Option<(String, String)> {
    let mut items = tcx.associated_items(imp).in_definition_order();
    let method = items.next()?.def_id;
    if items.next().is_some()
        || !matches!(tcx.def_kind(method), DefKind::AssocFn)
        || tcx.item_name(method).as_str() != "eq"
    {
        return None;
    }
    let method = method.as_local()?;
    let body = tcx.hir_maybe_body_owned_by(method)?;
    let [first, second] = body.params else { return None };
    let (local, wide) = if reverse { (second, first) } else { (first, second) };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let tail = block.expr?;
    let ExprKind::Call(function, [a, b]) = tail.kind else { return None };
    let ck = tcx.typeck(method);
    let plain = |v: &hir::Expr<'_>| !v.span.from_expansion() && ck.expr_adjustments(v).is_empty();
    let argument = |v: &hir::Expr<'_>| plain(v) || super::shared_reborrow(tcx, ck, v);
    if !block.stmts.is_empty() || !plain(tail) || !plain(function) || !argument(a) || !argument(b) {
        return None;
    }
    let ty::FnDef(id, args) = *ck.expr_ty(function).kind() else { return None };
    if !id.is_local()
        || tcx.def_kind(id) != DefKind::Fn
        || !args.skip_binder().is_empty()
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || !matches!(function.kind, ExprKind::Path(..))
    {
        return None;
    }
    let name = tcx.def_ident_span(id)?;
    if name.from_expansion() {
        return None;
    }
    let binding = |v: &hir::Expr<'_>, p: &hir::Pat<'_>| {
        let hir::PatKind::Binding(_, bound, _, None) = p.kind else { return false };
        matches!(v.kind,ExprKind::Path(ref q) if matches!(ck.qpath_res(q,v.hir_id),Res::Local(actual) if actual==bound))
    };
    let (order, mut value) = if binding(a, local.pat) {
        ("local_first", b)
    } else if binding(b, local.pat) {
        ("view_first", a)
    } else {
        return None;
    };
    // A rewritten right-hand operand is destructured in the header.
    // The reverse form still explicitly dereferences its receiver.
    let wide_pattern = if borrowed
        && !reverse
        && let hir::PatKind::Ref(inner, _, hir::Mutability::Not) = wide.pat.kind
    {
        inner
    } else if borrowed {
        let ExprKind::Unary(hir::UnOp::Deref, v) = value.kind else { return None };
        if !plain(v) || ck.type_dependent_def_id(value.hir_id).is_some() {
            return None;
        }
        value = v;
        wide.pat
    } else {
        wide.pat
    };
    if !binding(value, wide_pattern) {
        return None;
    }
    // The test harness changes the stable crate ID. A non-expanded
    // local definition has the same source site and disambiguated
    // compiler path in both builds.
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    let subject = if reverse { tr.args.type_at(1) } else { tr.self_ty() };
    let ty::Adt(adt, _) = *subject.kind() else { return None };
    let path = |did| tcx.def_path(did).to_string_no_crate_verbose();
    Some((format!("{order}:{}:{}", path(adt.did()), path(id)), location(tcx, name)))
}
