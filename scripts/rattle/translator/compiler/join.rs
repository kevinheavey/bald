//! Recognize alloc's inherent slice join on stable, standard byte views.
//! Keep the receiver unmodified, including its automatic borrow and deref.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, ty};
use hir::Mutability;
use rustc_span::sym;

pub(super) fn vector<'tcx>(tcx: TyCtxt<'tcx>, v: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *v.kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Vec, adt.did()) || args.len() != 2 {
        return None;
    }
    let ty::Adt(global, _) = *args.type_at(1).kind() else { return None };
    (global.did().krate == adt.did().krate
        && tcx.def_path(global.did()).to_string_no_crate_verbose() == "::alloc::Global")
        .then_some(args.type_at(0))
}

fn shared<'tcx>(v: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Ref(_, inner, Mutability::Not) = *v.kind() else { return None };
    Some(inner)
}

fn view<'tcx>(tcx: TyCtxt<'tcx>, v: ty::Ty<'tcx>) -> bool {
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    if shared(v) == Some(bytes) || vector(tcx, v) == Some(tcx.types.u8) {
        return true;
    }
    matches!(*v.kind(), ty::Adt(adt, args) if tcx.is_diagnostic_item(sym::Cow, adt.did())
        && args.len() == 2 && args.type_at(1) == bytes)
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::MethodCall(segment, receiver, [separator], _) = e.kind else { return None };
    let token = segment.ident;
    if e.span.from_expansion() || token.span.from_expansion() || segment.args.is_some() {
        return None;
    }
    let method = ck.type_dependent_def_id(e.hir_id)?;
    let record = match token.name.as_str() {
        "join"
            if method.krate == tcx.get_diagnostic_item(sym::Vec)?.krate && tcx.item_name(method).as_str() == "join" =>
        {
            let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(method)? else { return None };
            let ty::Slice(_) = tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return None };
            "join_bytes"
        }
        "__jb"
            if !method.is_local()
                && tcx.crate_name(method.krate).as_str() == "rt_join"
                && tcx.def_path(method).to_string_no_crate_verbose() == "::JoinBytes::__jb" =>
        {
            "join_bytes_result"
        }
        _ => return None,
    };
    let slice = shared(ck.expr_ty_adjusted(receiver))?;
    let ty::Slice(elem) = *slice.kind() else { return None };
    let recv = ck.expr_ty(receiver);
    let base = recv.peel_refs();
    if !(base == slice || vector(tcx, base) == Some(elem))
        || !view(tcx, elem)
        || shared(ck.expr_ty_adjusted(separator)) != Some(tcx.types.u8)
        || vector(tcx, ck.expr_ty(e)) != Some(tcx.types.u8)
    {
        return None;
    }
    let arg = ck.expr_ty(separator);
    let start = location(tcx, token.span);
    println!("{record}\t{start}\t{recv:?}\t{arg:?}");
    Some(())
}
