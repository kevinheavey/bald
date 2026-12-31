//! A function returning a promoted reference to a fieldless enum variant.
//! Follow the local constant through its own type-checking context.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, location, ty};
use hir::{BorrowKind, Mutability};

fn identify<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
) -> Option<(&'static str, String)> {
    let ExprKind::Block(block, None) = expr.kind else { return None };
    let last = block.expr?;
    let ExprKind::AddrOf(BorrowKind::Ref, Mutability::Not, place) = last.kind else { return None };
    let ExprKind::Path(ref operand) = place.kind else { return None };
    let owner = tcx.hir_enclosing_body_owner(expr.hir_id);
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn)
        || tcx.hir_body_owned_by(owner).value.hir_id != expr.hir_id
        || last.span.from_expansion()
        || (!ck.expr_adjustments(last).is_empty() && !super::shared_reborrow(tcx, ck, last))
        || [expr, place].iter().any(|e| e.span.from_expansion() || !ck.expr_adjustments(e).is_empty())
    {
        return None;
    }
    let (phase, init, types) = match block.stmts {
        [stmt] if let hir::StmtKind::Item(id) = stmt.kind => {
            let item = tcx.hir_item(id);
            let hir::ItemKind::Const(..) = item.kind else { return None };
            let Res::Def(DefKind::Const, d) = ck.qpath_res(operand, place.hir_id) else { return None };
            if item.span.from_expansion() || id.owner_id.to_def_id() != d {
                return None;
            }
            let c = d.as_local()?;
            ("named", tcx.hir_maybe_body_owned_by(c)?.value, tcx.typeck(c))
        }
        [] => ("direct", place, ck),
        _ => return None,
    };
    let ExprKind::Path(ref q) = init.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = types.qpath_res(q, init.hir_id) else { return None };
    let variant = tcx.opt_parent(ctor)?;
    let t = types.expr_ty(init);
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if init.span.from_expansion()
        || !types.expr_adjustments(init).is_empty()
        || t != ck.expr_ty(place)
        || !args.is_empty()
        || !adt.is_enum()
        || !adt.did().is_local()
        || tcx.opt_parent(variant) != Some(adt.did())
        || !adt.variant_with_id(variant).fields.is_empty()
    {
        return None;
    }
    let subject = tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose();
    let value = tcx.def_path(variant).to_string_no_crate_verbose();
    Some((phase, format!("{subject}\t{value}")))
}
pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, expr: &'tcx hir::Expr<'tcx>) {
    if let Some((phase, identity)) = identify(tcx, ck, expr) {
        println!(
            "promoted_variant\t{phase}\t{}\t{}\t{identity}",
            location(tcx, expr.span),
            location(tcx, expr.span.shrink_to_hi())
        );
    }
}
