//! Infer a bare index argument from the standard slice operation. The
//! nested Option callback otherwise leaves the element type undecided in
//! Rattle. Never infer usize from a method's spelling or a literal.
use super::*;

pub fn inspect(tcx: TyCtxt<'_>, owner: LocalDefId, report: bool) -> Option<hir::HirId> {
    let hir::Node::Expr(e) = tcx.hir_node_by_def_id(owner) else { return None };
    let ExprKind::Closure(closure) = e.kind else { return None };
    if e.span.from_expansion() || closure.kind != hir::ClosureKind::Closure {
        return None;
    }
    let body = tcx.hir_body(closure.body);
    let [param] = body.params else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, binding, ident, None) = param.pat.kind else { return None };
    let ExprKind::MethodCall(_, get, [callback], _) = body.value.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [index], _) = get.kind else { return None };
    if !matches!(callback.kind, ExprKind::Closure(..))
        || param.pat.span != ident.span
        || [param.pat.span, body.value.span, get.span, receiver.span, index.span, callback.span]
            .iter()
            .any(|s| s.from_expansion())
    {
        return None;
    }
    let ck = tcx.typeck(owner);
    if box_slice::binding(ck, index)? != binding
        || ck.expr_ty(index) != tcx.types.usize
        || !ck.expr_adjustments(index).is_empty()
        || !ck.expr_adjustments(get).is_empty()
        || !matches!(ck.expr_ty(receiver).peel_refs().kind(), ty::Slice(_))
    {
        return None;
    }
    let option = tcx.lang_items().option_type()?;
    let op = ck.type_dependent_def_id(body.value.hir_id)?;
    let method = ck.type_dependent_def_id(get.hir_id)?;
    let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(method) else { return None };
    if method.krate != option.krate
        || !matches!(tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(), ty::Slice(_))
        || tcx.item_name(method).as_str() != "get"
        || !matches!(ck.expr_ty(get).kind(),ty::Adt(adt,_) if adt.did()==option)
        || !tcx.impl_of_assoc(op).is_some_and(|i| tcx.inherent_impls(option).contains(&i))
        || !matches!(tcx.item_name(op).as_str(), "and_then" | "map" | "filter")
    {
        return None;
    }
    // For an omitted closure type the parser gives the inferred type
    // the pattern span. A written placeholder has its own span.
    let [ty] = closure.fn_decl.inputs else { return None };
    let segment = match ty.kind {
        hir::TyKind::Path(hir::QPath::Resolved(None, p))
            if matches!(p.res, Res::PrimTy(_))
                && p.segments.len() == 1
                && p.segments[0].ident.name.as_str() == "usize" =>
        {
            Some(p.segments[0].hir_id)
        }
        _ => None,
    };
    if !report {
        return segment;
    }
    let form = if param.ty_span == ident.span {
        "inferred"
    } else if segment.is_some() {
        "usize"
    } else {
        "written"
    };
    println!(
        "closure_index\t{form}\t{}\t{}\t{}\t{}\t{}",
        location(tcx, e.span),
        location(tcx, ident.span),
        location(tcx, ident.span.shrink_to_hi()),
        tcx.item_name(op),
        tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose()
    );
    segment
}
