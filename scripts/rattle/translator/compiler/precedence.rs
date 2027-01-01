//! Inherited constraints can reach a trait through more than one
//! supertrait. Identify paths carrying a Self-associated-type equality,
//! and identify calls on a blanket receiver where two traits compete.
use super::*;
use hir::def_id::DefId;
use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability};

fn this(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::Param(p) if p.index == 0)
}

fn inherited(tcx: TyCtxt<'_>, from: DefId) -> (Vec<DefId>, Vec<(DefId, DefId, DefId)>) {
    let parents = ty::elaborate::supertrait_def_ids(tcx, from).collect::<Vec<_>>();
    let mut equal = Vec::new();
    for &id in &parents {
        if !id.is_local() || tcx.generics_of(id).count() != 1 {
            continue;
        }
        for (predicate, _) in
            tcx.explicit_clauses_of(id).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id))
        {
            if let Some(p) = predicate.skip_norm_wip().as_projection_clause().and_then(|p| p.no_bound_vars())
                && p.projection_term.args.len() == 1
                && this(p.self_ty())
                && let Some(target) = p.term.as_type()
                && let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *target.kind()
                && args.len() == 1
                && this(args.type_at(0))
                && let Some(base) = tcx.trait_of_assoc(p.def_id())
                && tcx.trait_of_assoc(def_id) == Some(id)
                && base != id
            {
                equal.push((base, p.def_id(), def_id));
            }
        }
    }
    (parents, equal)
}

pub fn parents(tcx: TyCtxt<'_>, id: DefId) {
    if tcx.def_kind(id) != DefKind::Trait || tcx.generics_of(id).count() != 1 || tcx.def_span(id).from_expansion() {
        return;
    }
    let mut declared = vec![];
    for (c, span) in tcx.explicit_clauses_of(id).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id)) {
        if let Some(t) = c.skip_norm_wip().as_trait_clause().and_then(|t| t.no_bound_vars())
            && t.trait_ref.args.len() == 1
            && this(t.self_ty())
            && t.trait_ref.def_id.is_local()
            && t.trait_ref.def_id != id
            && !span.from_expansion()
        {
            declared.push((t.trait_ref.def_id, span));
        }
    }
    if declared.len() < 2 {
        return;
    }
    let paths = declared.into_iter().map(|(item, span)| (item, span, inherited(tcx, item))).collect::<Vec<_>>();
    for (strong, a, (_, witnesses)) in &paths {
        for &(base, original, target) in witnesses {
            for (weak, b, (ancestors, other)) in &paths {
                if ancestors.contains(&base) && !other.iter().any(|(_, o, _)| *o == original) {
                    println!(
                        "parent_order\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                        tcx.def_path_str(id),
                        location(tcx, *a),
                        tcx.def_path_str(*strong),
                        location(tcx, *b),
                        tcx.def_path_str(*weak),
                        tcx.def_path_str(original),
                        tcx.def_path_str(target)
                    );
                }
            }
        }
    }
}

// A single mutable autoref of a local variable of the blanket Self
// type. No autoderef, generic member, wrapper or macro-generated path.
pub fn call<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let (kind, position, recv, selected, args) = match e.kind {
        ExprKind::MethodCall(seg, recv, [_], _)
            if seg.args.is_none()
                && matches!(ck.expr_adjustments(recv), [a] if matches!(a.kind, Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Mut{..})))) =>
        {
            ("bound_method", seg.ident.span, recv, ck.type_dependent_def_id(e.hir_id)?, ck.node_args(e.hir_id))
        }
        ExprKind::Call(f, [loan, _]) => {
            let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, recv) = loan.kind else { return None };
            let ty::FnDef(method, args) = *ck.expr_ty(f).kind() else { return None };
            ("bound_qualified", f.span, recv, method, args.no_bound_vars()?)
        }
        _ => return None,
    };
    if [e.span, position, recv.span].iter().any(|s| s.from_expansion())
        || tcx.def_kind(owner) != DefKind::AssocFn
        || tcx.def_kind(selected) != DefKind::AssocFn
        || !matches!(ck.expr_ty(recv).kind(), ty::Param(_))
    {
        return None;
    }
    let ExprKind::Path(ref path) = recv.kind else { return None };
    let Res::Local(_) = ck.qpath_res(path, recv.hir_id) else { return None };
    let (imp, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(owner.to_def_id())? else { return None };
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    let parent = tcx.trait_of_assoc(selected)?;
    if tr.self_ty() != ck.expr_ty(recv)
        || !tr.def_id.is_local()
        || !selected.is_local()
        || parent == tr.def_id
        || args.len() != 1
        || args.type_at(0) != tr.self_ty()
        || ty::InstanceKind::Item(selected).requires_caller_location(tcx)
        || !tcx.fn_sig(selected).instantiate_identity().skip_norm_wip().skip_binder().safety().is_safe()
    {
        return None;
    }
    let name = tcx.item_name(selected);
    let alt = tcx
        .associated_items(tr.def_id)
        .in_definition_order()
        .find(|m| tcx.def_kind(m.def_id) == DefKind::AssocFn && tcx.item_name(m.def_id) == name)?;
    println!(
        "{kind}\t{}\t{}\t{}\t{}\t{}",
        location(tcx, e.span),
        location(tcx, position),
        tcx.def_path_str(selected),
        tcx.def_path_str(alt.def_id),
        tcx.def_path_str(owner)
    );
    Some(())
}
