//! Identify the actual union behind UnsafeCell::get. Avoid guessing from
//! the spelling of the field or a user-defined method called get.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, ty};

// A destructuring pattern can borrow or move the private cell
// without a field expression. Such a site has no supported rewrite.
pub fn binding<'t>(tcx: TyCtxt<'t>, ck: &TypeckResults<'t>, pat: &'t hir::Pat<'t>) {
    let hir::PatKind::Struct(_, fields, _) = pat.kind else { return };
    for field in fields {
        if let Some(ty) = ck.node_type_opt(field.pat.hir_id)
            && let ty::Adt(cell, args) = *ty.peel_refs().kind()
            && Some(cell.did()) == tcx.lang_items().unsafe_cell_type()
            && let ty::Adt(slot, _) = *args.type_at(0).kind()
            && slot.is_union()
            && slot.did().is_local()
            && tcx.parent(slot.did()).is_crate_root()
        {
            println!(
                "cell_owner\t{}\t{}\t{}",
                tcx.item_name(slot.did()),
                field.ident.name,
                location(tcx, field.ident.span)
            );
        }
    }
}

pub fn inspect<'t>(tcx: TyCtxt<'t>, ck: &TypeckResults<'t>, e: &'t hir::Expr<'t>) -> Option<()> {
    // Inventory the field itself as well. An access that takes its
    // address or hands out the cell without selecting a member must not
    // disappear just because there is no union projection at that site.
    if let ExprKind::Field(_, field) = e.kind
        && let ty::Adt(cell, args) = *ck.expr_ty(e).kind()
        && Some(cell.did()) == tcx.lang_items().unsafe_cell_type()
        && let ty::Adt(slot, _) = *args.type_at(0).kind()
        && slot.is_union()
        && slot.did().is_local()
        && tcx.parent(slot.did()).is_crate_root()
    {
        println!("cell_owner\t{}\t{}\t{}", tcx.item_name(slot.did()), field.name, location(tcx, field.span));
    }
    let (expr, field, operation) = match e.kind {
        ExprKind::Struct(_, [field], _) => (e, field.ident, "init"),
        ExprKind::Field(base, field) => (base, field, "place"),
        _ => return None,
    };
    let ty::Adt(slot, args) = *ck.expr_ty(expr).kind() else { return None };
    if !slot.is_union()
        || !slot.did().is_local()
        || !tcx.parent(slot.did()).is_crate_root()
        || args.len() != 2
        || slot.non_enum_variant().fields.len() != 2
    {
        return None;
    }
    let mut kind = operation;
    if operation == "place" {
        kind = "other";
        if let ExprKind::Unary(hir::UnOp::Deref, pointer) = expr.kind
            && let ExprKind::MethodCall(_, receiver, [], _) = pointer.kind
            && let Some(method) = ck.type_dependent_def_id(pointer.hir_id)
            && let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(method)
            && let ty::Adt(cell, _) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind()
            && Some(cell.did()) == tcx.lang_items().unsafe_cell_type()
            && tcx.item_name(method).as_str() == "get"
            && let ty::Adt(rcell, params) = *ck.expr_ty(receiver).kind()
            && rcell == cell
            && params.type_at(0) == ck.expr_ty(expr)
            && matches!(*ck.expr_ty(pointer).kind(),ty::RawPtr(p,hir::Mutability::Mut) if p==ck.expr_ty(expr))
            && ck.expr_adjustments(pointer).is_empty()
            && ck.expr_adjustments(expr).is_empty()
            && ck.expr_adjustments(e).is_empty()
            && ![pointer.span, receiver.span, expr.span].iter().any(|span| span.from_expansion())
        {
            kind = "cell";
        }
    }
    println!(
        "cell_union\t{}\t{}\t{}\t{}\t{}\t{}",
        tcx.item_name(slot.did()),
        kind,
        field.name,
        location(tcx, field.span),
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi())
    );
    Some(())
}
