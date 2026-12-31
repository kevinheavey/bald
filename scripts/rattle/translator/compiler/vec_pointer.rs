//! A call intended for Vec::as_mut_ptr must not fall through to a
//! same-named trait method or to the slice of initialized elements.
use super::{DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, box_slice, hir, join, location, slice_ptr, ty};
use hir::def_id::DefId;
use rustc_span::sym;

fn standard(tcx: TyCtxt<'_>, target: DefId) -> bool {
    let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(target) else { return false };
    let ty::Adt(def, _) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return false };
    target.krate == def.did().krate && tcx.is_diagnostic_item(sym::Vec, def.did())
}

fn helper(tcx: TyCtxt<'_>, target: DefId) -> Option<()> {
    let name = tcx.opt_item_name(target)?;
    match name.as_str() {
        "take"
            if target.krate == tcx.get_diagnostic_item(sym::From)?.krate
                && tcx.def_path(target).to_string_no_crate_verbose() == "::mem::take" =>
        {
            ()
        }
        "into_parts" | "from_parts" if standard(tcx, target) => (),
        "as_ptr" if slice_ptr::inherent(tcx, target) => (),
        _ => return None,
    }
    println!("vec_pointer_helper\t{name}");
    Some(())
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let (target, arg) = match e.kind {
        ExprKind::MethodCall(_, arg, [], _) => (ck.type_dependent_def_id(e.hir_id)?, Some(arg)),
        ExprKind::Call(f, args) => {
            let ExprKind::Path(ref path) = f.kind else { return None };
            let Res::Def(DefKind::Fn | DefKind::AssocFn, id) = ck.qpath_res(path, f.hir_id) else { return None };
            (id, if args.len() == 1 { args.first() } else { None })
        }
        _ => return None,
    };
    if tcx.opt_item_name(owner).is_some_and(|n| n.as_str() == "__vp")
        && tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose() == "::__vp"
    {
        return helper(tcx, target);
    }
    let tag = match tcx.opt_item_name(target)?.as_str() {
        "as_mut_ptr" if standard(tcx, target) => "vec_pointer",
        "__vp" if target.is_local() && tcx.def_path(target).to_string_no_crate_verbose() == "::__vp" => {
            "vec_pointer_after"
        }
        _ => return None,
    };
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner);
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let [param] = body.params else { return None };
    let hir::PatKind::Binding(_, local, _, None) = param.pat.kind else { return None };
    let arg = arg?;
    if !block.stmts.is_empty() || block.expr?.hir_id != e.hir_id || box_slice::binding(ck, arg)? != local {
        return None;
    }
    let mut v = ck.expr_ty(arg);
    let mut refs = 0;
    while let ty::Ref(_, inner, hir::Mutability::Mut) = *v.kind() {
        refs += 1;
        v = inner;
    }
    let item = join::vector(tcx, v)?;
    if refs == 0
        || !matches!(*ck.expr_ty_adjusted(arg).kind(),ty::Ref(_,inner,hir::Mutability::Mut) if inner==v)
        || !matches!(*ck.expr_ty(e).kind(),ty::RawPtr(element,hir::Mutability::Mut) if element==item)
        || !ck.expr_adjustments(e).is_empty()
    {
        return None;
    }
    println!(
        "{tag}\t{}\t{}\t{}\t{}\t{}\t{refs}\t{item:?}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        location(tcx, arg.span),
        location(tcx, arg.span.shrink_to_hi()),
        location(tcx, param.pat.span)
    );
    Some(())
}
