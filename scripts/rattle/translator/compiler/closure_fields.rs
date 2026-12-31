//! Rust can capture the referent of a single shared field. Capturing
//! the enclosing struct instead may require unrelated fields to be Sync.
use super::*;
use rustc_middle::hir::place::{PlaceBase, ProjectionKind};
use rustc_middle::ty::adjustment::{Adjust, DerefAdjustKind};

// Limit this to an actual Sync obligation on this argument. A method
// with a similar name or an unrelated bound is insufficient.
fn shared_argument<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, closure: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let hir::Node::Expr(call) = tcx.parent_hir_node(closure.hir_id) else { return None };
    if call.span.from_expansion() {
        return None;
    }
    let (target, args, offset) = match call.kind {
        ExprKind::MethodCall(_, _, args, _) => (ck.type_dependent_def_id(call.hir_id)?, args, 1),
        ExprKind::Call(f, args) => {
            let ExprKind::Path(ref path) = f.kind else { return None };
            let Res::Def(DefKind::Fn | DefKind::AssocFn, def) = ck.qpath_res(path, f.hir_id) else { return None };
            (def, args, 0)
        }
        _ => return None,
    };
    let index = args.iter().position(|arg| arg.hir_id == closure.hir_id)? + offset;
    let sig = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
    let ty::Param(param) = sig.inputs().get(index)?.kind() else { return None };
    let sync = tcx.lang_items().sync_trait()?;
    let identity = ty::GenericArgs::identity_for_item(tcx, target);
    for (clause, _) in tcx.explicit_clauses_of(target).instantiate_own(tcx, identity) {
        if let Some(bound) = clause.skip_norm_wip().as_trait_clause().and_then(|c| c.no_bound_vars())
            && bound.polarity == ty::ClausePolarity::Positive
            && bound.trait_ref.def_id == sync
            && matches!(bound.trait_ref.self_ty().kind(),ty::Param(p) if p == param)
        {
            return Some(());
        }
    }
    None
}

pub fn inspect(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<()> {
    let hir::Node::Expr(c) = tcx.hir_node_by_def_id(owner) else { return None };
    let ExprKind::Closure(cl) = c.kind else { return None };
    if cl.kind != hir::ClosureKind::Closure
        || !matches!(cl.capture_clause, hir::CaptureBy::Ref)
        || !cl.explicit_captures.is_empty()
    {
        return None;
    }
    let b = tcx.hir_body(cl.body);
    let ExprKind::Call(func, _) = b.value.kind else { return None };
    let ExprKind::Field(base, field) = func.kind else { return None };
    if [c.span, b.value.span, func.span, base.span, field.span].iter().any(|s| s.from_expansion()) {
        return None;
    }
    let ck = tcx.typeck(owner);
    let local = box_slice::binding(ck, base)?;
    let ty::Ref(_, referent, hir::Mutability::Not) = *ck.expr_ty(base).kind() else { return None };
    let ty::Adt(def, _) = *referent.kind() else { return None };
    let [adjust] = ck.expr_adjustments(base) else { return None };
    if !def.is_struct()
        || !matches!(adjust.kind, Adjust::Deref(DerefAdjustKind::Builtin))
        || adjust.target != referent
        || def.repr().packed()
    {
        return None;
    }
    let ty::Ref(_, obj, hir::Mutability::Not) = *ck.expr_ty(func).kind() else { return None };
    let ty::Dynamic(traits, _) = *obj.kind() else { return None };
    let sync = tcx.lang_items().sync_trait()?;
    let function = tcx.lang_items().fn_trait()?;
    let method = ck.type_dependent_def_id(b.value.hir_id)?;
    if traits.principal_def_id() != Some(function)
        || !traits.auto_traits().any(|x| x == sync)
        || tcx.trait_of_assoc(method) != Some(function)
    {
        return None;
    }
    shared_argument(tcx, ck, c)?;
    // The place captured by rustc must be *(*local).field with no
    // capture of the enclosing object or any of its other fields.
    let key = ty::UpvarId::new(local, owner);
    let mut roots = tcx.closure_captures(owner).iter().filter(|cap| cap.place.base == PlaceBase::Upvar(key));
    let first = roots.next()?;
    let [deref, slot, last] = first.place.projections.as_slice() else { return None };
    if !matches!(first.info.capture_kind, ty::UpvarCapture::ByRef(ty::BorrowKind::Immutable))
        || roots.next().is_some()
        || deref.kind != ProjectionKind::Deref
        || last.kind != ProjectionKind::Deref
        || !matches!(slot.kind,ProjectionKind::Field(ix,_) if ix==ck.field_index(func.hir_id))
    {
        return None;
    }
    println!(
        "field_capture\t{}\t{}\t{}\t{}\t{}\t{}",
        location(tcx, c.span),
        location(tcx, c.span.shrink_to_hi()),
        location(tcx, base.span),
        location(tcx, field.span.shrink_to_hi()),
        first.var_ident.name,
        field.name
    );
    Some(())
}
