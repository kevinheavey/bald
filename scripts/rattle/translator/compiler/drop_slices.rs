//! Capture the origin, concrete element and transfer of a slice pointer.
//! A scalar pointer with a similarly named producer is never a candidate.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, box_slice, hir, location, ty};
use rustc_span::{Span, sym};

// Wrapping a borrow of a temporary in a function call can shorten the
// temporary's lifetime. Accept only explicit dereferences rooted at an
// argument, record each operand type and the resolved DerefMut methods,
// and compare the individual chains after type checking the new call.
fn dereferences<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<String> {
    let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, mut place) = e.kind else { return None };
    let mut steps = vec![];
    while let ExprKind::Unary(hir::UnOp::Deref, base) = place.kind {
        use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability};
        let adjustments = ck.expr_adjustments(place);
        if place.span.from_expansion()
            || !(adjustments.is_empty()
                || matches!(adjustments,[a] if matches!(a.kind,Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Mut{..})))))
        {
            return None;
        }
        let method = ck.type_dependent_def_id(place.hir_id);
        steps.push((
            ck.expr_ty(place),
            ck.expr_ty(base),
            (method, ck.node_args(place.hir_id)),
            ck.expr_ty_adjusted(place),
        ));
        place = base;
    }
    let root = box_slice::binding(ck, place)?;
    if steps.is_empty()
        || root.owner != e.hir_id.owner
        || place.span.from_expansion()
        || !matches!(tcx.parent_hir_node(root), hir::Node::Param(_))
    {
        return None;
    }
    let fp = super::projection::fingerprint(tcx, &steps);
    Some(format!("{:?}.{fp:?}", root.local_id))
}

// Debug printing of a local projection embeds the crate disambiguator,
// which is different for --test. Keep its resolution and parameter
// position stable across the two modes. The complete chain fingerprint
// remains exact within each mode.
fn element_name(tcx: TyCtxt<'_>, element: ty::Ty<'_>) -> String {
    if let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *element.kind()
        && def_id.is_local()
        && args.len() == 1
        && let ty::Param(param) = args.type_at(0).kind()
    {
        return format!("{}({param:?})", tcx.def_path(def_id).to_string_no_crate_verbose());
    }
    format!("{element:?}")
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
    if e.span.from_expansion() || f.span.from_expansion() || arg.span.from_expansion() {
        return None;
    }
    let ty::FnDef(def, params) = *ck.expr_ty(f).kind() else { return None };
    if def != id {
        return None;
    }
    // detach has a late-bound input lifetime. Its element type must
    // still be independent of that binder.
    let params = params.no_bound_vars()?;
    let start = location(tcx, f.span);
    if id.is_local() && matches!(tcx.item_name(id).as_str(), "destroy" | "detach") {
        let parent = tcx.parent(id);
        if !parent.is_crate_root()
            && tcx.parent(parent).is_crate_root()
            && tcx.opt_item_name(parent).is_some_and(|s| s.as_str() == "__rt_slice_cleanup")
        {
            let element = params.first()?.as_type()?;
            if tcx.item_name(id).as_str() == "destroy" {
                println!("destroyed_slice\t{start}\t{}", element_name(tcx, element));
            } else if let Some(chain) = dereferences(tcx, ck, arg) {
                println!("detached_place\t{start}\t{chain}");
            }
        }
        return None;
    }
    if !tcx.is_diagnostic_item(sym::ptr_drop_in_place, id) || !ck.expr_adjustments(arg).is_empty() {
        return None;
    }
    let ty::RawPtr(slice, hir::Mutability::Mut) = *ck.expr_ty(arg).kind() else { return None };
    let ty::Slice(element) = slice.kind() else { return None };
    if params.type_at(0) != slice {
        return None;
    }
    let element = element_name(tcx, *element);
    let range = |s: Span| format!("{}\t{}", location(tcx, s), location(tcx, s.shrink_to_hi()));
    let call = range(f.span);
    if let Some(producer) = box_slice::raw_parts(tcx, ck, arg) {
        println!("destroy_slice\t{call}\t{element}\tparts\t{}", range(producer));
        return Some(());
    }
    let local = box_slice::binding(ck, arg)?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = decl.pat.kind else { return None };
    let init = decl.init?;
    if local != binding
        || local.owner != arg.hir_id.owner
        || decl.span.from_expansion()
        || decl.ty?.span.from_expansion()
        || init.span.from_expansion()
        || !ck.node_types().contains_key(init.hir_id)
    {
        return None;
    }
    let ty::Ref(_, borrowed, hir::Mutability::Mut) = *ck.expr_ty(init).kind() else { return None };
    if borrowed != slice || ck.expr_ty_adjusted(init) != ck.expr_ty(arg) {
        return None;
    }
    let kind = if matches!(init.kind, ExprKind::Call(..) | ExprKind::MethodCall(..)) {
        "borrow"
    } else {
        let chain = dereferences(tcx, ck, init)?;
        println!("detach_place\t{}\t{chain}", location(tcx, init.span));
        "place"
    };
    println!("destroy_slice\t{call}\t{element}\t{kind}\t{}\t{}\t{local:?}", range(decl.ty?.span), range(init.span));
    Some(())
}
