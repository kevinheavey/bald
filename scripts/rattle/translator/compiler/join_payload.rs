//! A catch_unwind result and a scoped (or ordinary) thread join meet
//! in a local enum. Identify the two constructors and the complete,
//! two-arm match before giving the common error its concrete type.
use super::{DefKind, ExprKind, Res, Span, TyCtxt, TypeckResults, hir, location, ty};
use hir::{
    BindingMode, PatKind,
    def_id::{DefId, LocalDefId},
};

fn variant(tcx: TyCtxt<'_>, res: Res) -> Option<DefId> {
    let Res::Def(DefKind::Ctor(..), ctor) = res else { return None };
    if !ctor.is_local() {
        return None;
    }
    let id = tcx.parent(ctor);
    (tcx.def_kind(id) == DefKind::Variant).then_some(id)
}

fn function<'tcx>(ck: &TypeckResults<'tcx>, expr: &hir::Expr<'tcx>) -> Option<DefId> {
    let ExprKind::Path(ref q) = expr.kind else { return None };
    let Res::Def(DefKind::Fn, id) = ck.qpath_res(q, expr.hir_id) else { return None };
    Some(id)
}

pub(super) fn storage<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, expr: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(ctor, [value]) = expr.kind else { return None };
    let ExprKind::Call(f, [_]) = value.kind else { return None };
    let ExprKind::Path(ref q) = ctor.kind else { return None };
    let id = variant(tcx, ck.qpath_res(q, ctor.hir_id))?;
    let callee = function(ck, f)?;
    let std = tcx.lang_items().panic_impl()?.krate;
    if callee.krate != std
        || tcx.crate_name(std).as_str() != "std"
        || tcx.def_path_str(callee) != "std::panic::catch_unwind"
        || [expr, ctor, value, f].iter().any(|e| e.span.from_expansion() || !ck.expr_adjustments(e).is_empty())
    {
        return None;
    }
    println!(
        "join_storage\t{}\t{:?}\t{}",
        tcx.def_path(id).to_string_no_crate_verbose(),
        tcx.def_path_hash(callee),
        location(tcx, expr.span)
    );
    Some(())
}

fn spelling(tcx: TyCtxt<'_>, t: &hir::Ty<'_>) -> Option<&'static str> {
    let hir::TyKind::Path(hir::QPath::Resolved(None, p)) = t.kind else { return None };
    if t.span.from_expansion() {
        return None;
    }
    let Res::Def(kind, id) = p.res else { return None };
    match kind {
        DefKind::TyAlias
            if id.krate == tcx.lang_items().panic_impl()?.krate
                && tcx.crate_name(id.krate).as_str() == "std"
                && tcx.def_path_str(id) == "std::thread::Result" =>
        {
            Some("alias")
        }
        DefKind::Enum if tcx.is_diagnostic_item(rustc_span::sym::Result, id) => Some("explicit"),
        _ => None,
    }
}

fn binding<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, arm: &hir::Arm<'tcx>) -> Option<(DefId, hir::HirId)> {
    let PatKind::TupleStruct(ref path, [p], rest) = arm.pat.kind else { return None };
    let PatKind::Binding(BindingMode::NONE, id, _, None) = p.kind else { return None };
    if rest.as_opt_usize().is_some()
        || arm.guard.is_some()
        || [arm.pat.span, p.span, arm.body.span].iter().any(|s| s.from_expansion())
        || !ck.expr_adjustments(arm.body).is_empty()
    {
        return None;
    }
    Some((variant(tcx, ck.qpath_res(path, arm.pat.hir_id))?, id))
}
fn refers<'tcx>(ck: &TypeckResults<'tcx>, expr: &hir::Expr<'tcx>, id: hir::HirId) -> bool {
    matches!(expr.kind,ExprKind::Path(ref p) if matches!(ck.qpath_res(p,expr.hir_id),Res::Local(v) if v==id))
        && !expr.span.from_expansion()
        && ck.expr_adjustments(expr).is_empty()
}
fn unmap<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, bool)> {
    if let ExprKind::MethodCall(segment, inner, [f], _) = e.kind
        && segment.ident.name.as_str() == "map_err"
    {
        let map = ck.type_dependent_def_id(e.hir_id)?;
        let ty::Adt(r, args) = *ck.expr_ty(inner).kind() else { return None };
        let ExprKind::Path(ref q) = f.kind else { return None };
        let Res::Def(DefKind::AssocFn, method) = ck.qpath_res(q, f.hir_id) else { return None };
        if !tcx.is_diagnostic_item(rustc_span::sym::Result, r.did())
            || map.krate != r.did().krate
            || !matches!(tcx.assoc_parent(map), Some((_, DefKind::Impl { of_trait: false })))
            || !method.is_local()
            || tcx.def_path(method).to_string_no_crate_verbose() != "::__rattle_threads::IntoPayload::payload"
            || !ck.expr_adjustments(f).is_empty()
            || args.len() != 2
            || ck.expr_ty(e) != ck.expr_ty(inner)
            || [f, e, inner].iter().any(|e| e.span.from_expansion())
        {
            return None;
        }
        Some((inner, true))
    } else {
        Some((e, false))
    }
}

pub(super) fn result<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    body: &'tcx hir::Body<'tcx>,
    ck: &TypeckResults<'tcx>,
) -> Option<()> {
    let ExprKind::Block(block, _) = body.value.kind else { return None };
    let tail = block.expr?;
    let ExprKind::Match(source, [a, b], hir::MatchSource::Normal) = tail.kind else { return None };
    if source.span.from_expansion() || tail.span.from_expansion() || !ck.expr_adjustments(tail).is_empty() {
        return None;
    }
    let decl = tcx.hir_node_by_def_id(owner).fn_decl()?;
    let hir::FnRetTy::Return(out) = decl.output else { return None };
    let form = spelling(tcx, out)?;
    let (plain, joined) = if matches!(a.body.kind, ExprKind::Path(_)) { (a, b) } else { (b, a) };
    let (data, d) = binding(tcx, ck, plain)?;
    let (task, h) = binding(tcx, ck, joined)?;
    if data == task || tcx.parent(data) != tcx.parent(task) || !refers(ck, plain.body, d) {
        return None;
    }
    let ty::Adt(adt, _) = *ck.expr_ty(source).kind() else { return None };
    if adt.did() != tcx.parent(data) || adt.variants().len() != 2 {
        return None;
    }
    let hir::Node::Variant(v) = tcx.hir_node_by_def_id(data.expect_local()) else { return None };
    let [field] = v.data.fields() else { return None };
    if spelling(tcx, field.ty)? != form {
        return None;
    }
    let (call, mapped) = unmap(tcx, ck, joined.body)?;
    let ExprKind::MethodCall(seg, handle, [], _) = call.kind else { return None };
    if seg.ident.name.as_str() != "join"
        || !refers(ck, handle, h)
        || !ck.expr_adjustments(call).is_empty()
        || ck.expr_ty(call) != ck.expr_ty(plain.body)
    {
        return None;
    }
    let ty::Adt(result, _) = *ck.expr_ty(call).kind() else { return None };
    if !tcx.is_diagnostic_item(rustc_span::sym::Result, result.did()) {
        return None;
    }
    let ty::Adt(ty, _) = *ck.expr_ty(handle).kind() else { return None };
    let method = ck.type_dependent_def_id(call.hir_id)?;
    let std = tcx.lang_items().panic_impl()?.krate;
    if ty.did().krate != std
        || method.krate != std
        || tcx.crate_name(std).as_str() != "std"
        || !matches!(tcx.assoc_parent(method), Some((_, DefKind::Impl { of_trait: false })))
    {
        return None;
    }
    let handle = match tcx.def_path_str(ty.did()).as_str() {
        "std::thread::ScopedJoinHandle" => "scoped",
        "std::thread::JoinHandle" => "unscoped",
        _ => return None,
    };
    let state = match (form, mapped) {
        ("alias", false) => "alias",
        ("explicit", false) => "explicit",
        ("explicit", true) => "mapped",
        _ => return None,
    };
    let span = |s: Span| format!("{}\t{}", location(tcx, s), location(tcx, s.shrink_to_hi()));
    println!(
        "join_merge\t{state}\t{}\t{}\t{}\t{:?}\t{handle}\t{:?}\t{}\t{}\t{}",
        tcx.def_path(data).to_string_no_crate_verbose(),
        tcx.def_path(task).to_string_no_crate_verbose(),
        tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose(),
        tcx.def_path_hash(method),
        [data, task, owner.to_def_id()].map(|id| tcx.def_path_hash(id)),
        span(field.ty.span),
        span(out.span),
        span(call.span)
    );
    Some(())
}
