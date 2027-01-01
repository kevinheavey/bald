//! A fresh standard Rc/Arc unsized from [T; N] to [T]. The two stages
//! below must agree at the adjusted callee span. Nothing here transfers
//! an existing allocation, changes its ownership count or clones a T.
use super::{DefKind, ExprKind, LocalDefId, TyCtxt, TypeckResults, hir, location, ty};
use rustc_span::sym;
use ty::adjustment::{Adjust, PointerCoercion};

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ty::FnDef(method, _) = *ck.expr_ty(f).kind() else { return None };
    if tcx.def_kind(method) != DefKind::AssocFn
        || e.span.from_expansion()
        || f.span.from_expansion()
        || !matches!(f.kind, ExprKind::Path(_))
        || !ck.expr_adjustments(arg).is_empty()
    {
        return None;
    }
    let array = ck.expr_ty(arg);
    let ty::Array(item, _) = *array.kind() else { return None };
    let result = ck.expr_ty_adjusted(e);
    let ty::Adt(handle, args) = *result.kind() else { return None };
    let id = handle.did();
    if !(tcx.is_diagnostic_item(sym::Arc, id) || tcx.is_diagnostic_item(sym::Rc, id))
        || args.len() != 2
        || !matches!(*args.type_at(0).kind(),ty::Slice(t) if t == item)
        || !matches!(*args.type_at(1).kind(),ty::Adt(a,_) if a.did().krate == id.krate
            && tcx.def_path(a.did()).to_string_no_crate_verbose() == "::alloc::Global")
    {
        return None;
    }
    let op = match tcx.item_name(method).as_str() {
        "new" => {
            let ty::Adt(source, types) = *ck.expr_ty(e).kind() else { return None };
            if source != handle
                || types.type_at(0) != array
                || types.type_at(1) != args.type_at(1)
                || !tcx.inherent_impls(id).contains(&tcx.impl_of_assoc(method)?)
                || !matches!(ck.expr_adjustments(e),[a] if matches!(a.kind, Adjust::Pointer(PointerCoercion::Unsize)))
            {
                return None;
            }
            "new"
        }
        "from" => {
            // Resolve the concrete From<[T; N]> impl. A same-named
            // trait or a user-defined conversion is not a witness.
            let params = ck.node_args(f.hir_id);
            if !ck.expr_adjustments(e).is_empty()
                || tcx.trait_of_assoc(method)? != tcx.get_diagnostic_item(sym::From)?
                || params.len() != 2
                || params.type_at(0) != result
                || params.type_at(1) != array
            {
                return None;
            }
            let env = ty::TypingEnv::post_analysis(tcx, owner);
            let resolved = ty::Instance::try_resolve(tcx, env, method, params).ok()??;
            let ty::InstanceKind::Item(target) = resolved.def else { return None };
            if target.krate != id.krate || tcx.impl_of_assoc(target).is_none() {
                return None;
            }
            "from"
        }
        _ => return None,
    };
    println!(
        "shared_array\t{op}\t{}\t{}\t{}\t{array:?}",
        location(tcx, f.span),
        location(tcx, f.span.shrink_to_hi()),
        tcx.item_name(id),
    );
    Some(())
}
