//! Identify boolean parameters by type, with nominal owner and trait
//! identities. Path aliases, re-exports and spelling of a method don't
//! determine whether a use is affected by splitting a blanket impl.
use super::*;
use hir::def_id::DefId;

pub(super) fn name(tcx: TyCtxt<'_>, id: DefId) -> String {
    format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

pub(super) fn parameter<'tcx>(tcx: TyCtxt<'tcx>, owner: ty::Ty<'tcx>) -> Option<DefId> {
    let ty::Adt(adt, args) = owner.kind() else { return None };
    if args.len() != 1 || !matches!(args[0].as_const()?.kind(), ConstKind::Param(_)) {
        return None;
    }
    let [param] = tcx.generics_of(adt.did()).own_params.as_slice() else { return None };
    tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip().is_bool().then_some(adt.did())
}

pub fn declaration(tcx: TyCtxt<'_>, def: DefId) {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    let site = location(tcx, tcx.def_span(def));
    let key = name(tcx, tr.def_id);
    // Include all impls. A second owner can inherit a default from
    // a trait declared in another package.
    println!("boolean_impl\t{site}\t{key}");
}

// For a conditional trait default, preserve the selected *value*. Copying
// either expression into an impl would resolve names in the wrong module.
fn arm<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, ty: ty::Ty<'tcx>) -> Option<u128> {
    let ExprKind::Block(block, None) = e.kind else { return None };
    let value = block.expr?;
    let ExprKind::Path(ref q) = value.kind else { return None };
    let Res::Def(DefKind::Const, item) = ck.qpath_res(q, value.hir_id) else { return None };
    if !block.stmts.is_empty()
        || !item.is_local()
        || tcx.generics_of(item).count() != 0
        || value.span.from_expansion()
        || ck.expr_ty(value) != ty
    {
        return None;
    }
    tcx.const_eval_poly(item).ok()?.try_to_bits_for_ty(tcx, ty::TypingEnv::fully_monomorphized(), ty)
}

pub fn conditional<'tcx>(tcx: TyCtxt<'tcx>, item: LocalDefId, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let ExprKind::If(cond, yes, Some(no)) = e.kind else { return };
    if !matches!(tcx.def_kind(item), DefKind::AssocConst { .. })
        || e.span.from_expansion()
        || tcx.hir_body_owned_by(item).value.hir_id != e.hir_id
    {
        return;
    }
    let Some((tr, DefKind::Trait)) = tcx.assoc_parent(item.to_def_id()) else { return };
    let ty = ck.expr_ty(e);
    if let ty::Uint(..) = ty.kind()
        && let ExprKind::Path(ref q) = cond.kind
        && let Res::Def(DefKind::AssocConst { .. }, flag) = ck.qpath_res(q, cond.hir_id)
        && tcx.trait_of_assoc(flag) == Some(tr)
        && ck.expr_ty(cond).is_bool()
        && !cond.span.from_expansion()
        && let Some(first) = arm(tcx, ck, yes, ty)
        && let Some(second) = arm(tcx, ck, no, ty)
        && let Some(span) = tcx.def_ident_span(item)
    {
        println!(
            "boolean_default\t{}\t{}\t{}\t{}\t{ty}\t{first}\t{second}",
            location(tcx, span),
            name(tcx, tr),
            tcx.item_name(item.to_def_id()),
            tcx.item_name(flag)
        );
    }
}

// Called at a resolved const parameter in the body of an associated
// constant. Leave independent constants on boolean owners untouched.
pub fn operand(tcx: TyCtxt<'_>, item: LocalDefId, param: DefId) {
    if !matches!(tcx.def_kind(item), DefKind::AssocConst { .. }) {
        return;
    }
    let Some((def, DefKind::Impl { of_trait: true })) = tcx.assoc_parent(item.to_def_id()) else { return };
    if tcx.parent(param) != def {
        return;
    }
    let tr = tcx.impl_trait_ref(def).skip_binder();
    if tr.def_id.is_local()
        && tr.args.len() == 1
        && let Some(owner) = parameter(tcx, tr.self_ty())
        && owner.is_local()
        && tcx.parent(def) == tcx.parent(owner)
        && tcx.parent(def) == tcx.parent(tr.def_id)
    {
        println!(
            "boolean_candidate\t{}\t{}\t{}",
            location(tcx, tcx.def_span(def)),
            name(tcx, tr.def_id),
            name(tcx, owner)
        );
    }
}

// A function item may be passed directly as the mapping operation. These
// standard methods invoke it once or discard it. They cannot expose its
// address, return the item or take a function pointer in its place.
fn mapper<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> bool {
    let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return false };
    let ExprKind::MethodCall(_, _, args, _) = parent.kind else { return false };
    let Some(id) = ck.type_dependent_def_id(parent.hir_id) else { return false };
    let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(id) else { return false };
    let ty::Adt(adt, _) = tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return false };
    if !(tcx.is_diagnostic_item(rustc_span::sym::Option, adt.did())
        || tcx.is_diagnostic_item(rustc_span::sym::Result, adt.did()))
    {
        return false;
    }
    matches!((tcx.item_name(id).as_str(), args.len()), ("map", 1) | ("map_or" | "map_or_else", 2))
        && args.last().is_some_and(|arg| arg.hir_id == e.hir_id)
        && ck.expr_adjustments(e).is_empty()
        && matches!(ck.expr_ty(e).kind(), ty::FnDef(..))
        && !parent.span.from_expansion()
}

pub fn usage<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, id: DefId) {
    if !matches!(tcx.def_kind(id), DefKind::AssocFn | DefKind::AssocConst { .. }) {
        return;
    }
    if let ExprKind::Path(hir::QPath::TypeRelative(_, segment)) = e.kind
        && !segment.ident.span.from_expansion()
    {
        println!("boolean_binding\t{}", location(tcx, segment.ident.span));
    }
    let Some(tr) = tcx.trait_of_assoc(id) else { return };
    let Some(owner) = ck.node_args(e.hir_id).first().and_then(|a| a.as_type()).and_then(|t| parameter(tcx, t)) else {
        return;
    };
    let call = matches!(tcx.parent_hir_node(e.hir_id),
        hir::Node::Expr(hir::Expr { kind: ExprKind::Call(callee, _), .. }) if e.hir_id == callee.hir_id);
    let (kind, span) = match e.kind {
        ExprKind::Path(hir::QPath::TypeRelative(_, seg)) if call && !e.span.from_expansion() => {
            ("direct", seg.ident.span)
        }
        ExprKind::Path(hir::QPath::TypeRelative(_, seg)) if !e.span.from_expansion() && mapper(tcx, ck, e) => {
            ("mapper", seg.ident.span)
        }
        _ => ("unsupported", e.span),
    };
    println!(
        "boolean_use\t{}\t{}\t{}\t{}\t{kind}",
        location(tcx, span),
        name(tcx, tr),
        name(tcx, owner),
        tcx.item_name(id)
    );
}

pub fn expansion(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) {
    if let ExprKind::Match(..) = e.kind
        && e.span.from_expansion()
        && let data = e.span.ctxt().outer_expn_data()
        && let Some(id) = data.macro_def_id
        && tcx.get_diagnostic_item(rustc_span::sym::From).is_some_and(|d| d.krate == id.krate)
        && tcx.item_name(id).as_str() == "matches"
    {
        println!("boolean_match\t{}", location(tcx, data.call_site));
    }
}
