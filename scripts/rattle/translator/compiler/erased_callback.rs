//! A higher-ranked function item passed through an explicitly monomorphic
//! C pointer can lose its lifetime in Rattle. Look for the precise point
//! where the original program immediately erases the boxed object to void.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, ty};
use rustc_middle::ty::adjustment::{Adjust, PointerCoercion};
use rustc_span::sym;

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) {
    let ExprKind::Call(op, [cast]) = e.kind else { return };
    let ExprKind::Cast(src, _) = cast.kind else { return };
    let ty::FnDef(intrinsic, params) = *ck.expr_ty(op).kind() else { return };
    if !tcx.is_intrinsic(intrinsic, sym::transmute)
        || [op, cast, e, src].iter().any(|expr| expr.span.from_expansion())
        || !matches!(src.kind, ExprKind::Path(_))
        || [op, cast, e].iter().any(|expr| !ck.expr_adjustments(expr).is_empty())
    {
        return;
    }
    let original = ck.expr_ty(src);
    let ty::FnDef(item, substs) = *original.kind() else { return };
    let Some(params) = params.no_bound_vars() else { return };
    let Some(substs) = substs.no_bound_vars() else { return };
    let from = ck.expr_ty(cast);
    let to = ck.expr_ty(e);
    let [adjust] = ck.expr_adjustments(src) else { return };
    if !item.is_local()
        || tcx.def_kind(item) != DefKind::Fn
        || !substs.is_empty()
        || !matches!(adjust.kind, Adjust::Pointer(PointerCoercion::ReifyFnPointer(_)))
        || adjust.target != from
        || !matches!(params.type_at(0).kind(), ty::FnPtr(..))
        || params.type_at(1) != to
        || !matches!((from.kind(), to.kind()), (ty::FnPtr(..), ty::FnPtr(..)))
        || ty::InstanceKind::Item(item).requires_caller_location(tcx)
    {
        return;
    }

    let sig = original.fn_sig(tcx);
    let actual = sig.skip_binder();
    let pointer = from.fn_sig(tcx);
    // The two explicit for<'a> binders have different definition IDs.
    if tcx.anonymize_bound_vars(params.type_at(0).fn_sig(tcx)) != tcx.anonymize_bound_vars(pointer) {
        return;
    }
    let Some(dest) = to.fn_sig(tcx).no_bound_vars() else { return };
    let c = rustc_abi::ExternAbi::C { unwind: false };
    if sig.bound_vars().len() != 1
        || actual.abi() != c
        || dest.abi() != c
        || actual.c_variadic()
        || dest.c_variadic()
        || actual.safety().is_unsafe()
        || dest.safety().is_unsafe()
        || actual.output() != dest.output()
        || !actual.output().is_integral()
    {
        return;
    }
    let [data] = actual.inputs() else { return };
    let [opaque] = dest.inputs() else { return };
    let ty::RawPtr(boxed, hir::Mutability::Mut) = *data.kind() else { return };
    let ty::Adt(adt, args) = *boxed.kind() else { return };
    if !adt.is_box() {
        return;
    }
    let ty::Dynamic(bounds, region) = *args.type_at(0).kind() else { return };
    let ty::RawPtr(void, hir::Mutability::Mut) = *opaque.kind() else { return };
    if !matches!(region.kind(), ty::ReBound(..))
        || bounds.principal_def_id() != tcx.lang_items().fn_mut_trait()
        || !matches!(void.kind(),ty::Adt(adt,_) if Some(adt.did())==tcx.lang_items().c_void())
    {
        return;
    }
    let erased = |s| tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(s));
    let mode = if pointer.bound_vars().is_empty() && erased(pointer) == erased(sig) {
        "implicit"
    } else if tcx.anonymize_bound_vars(sig) == tcx.anonymize_bound_vars(pointer) {
        "bound"
    } else {
        return;
    };

    let ty_name = |t: ty::Ty<'tcx>| ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(t.to_string()));
    let owner = tcx.def_path_str(e.hir_id.owner.to_def_id());
    let callback = tcx.def_path_str(item);
    println!(
        "erased_callback\t{}\t{}\t{mode}\t{owner}\t{callback}\t{}\t{}\t{}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        ty_name(ty::Ty::new_fn_ptr(tcx, tcx.anonymize_bound_vars(sig))),
        ty_name(ty::Ty::new_fn_ptr(tcx, tcx.anonymize_bound_vars(pointer))),
        ty_name(to)
    );
}
