//! When a generic collection builds the owned arm of Cow by delegating
//! to precisely the same trait on B::Owned, the method can keep its body
//! in the Rust dialect. Identify the two standard definitions and the
//! original dispatch independently of the caller's imports.
use super::*;
use hir::def_id::DefId;
use rustc_span::sym;

pub fn inspect(tcx: TyCtxt<'_>, id: DefId) -> Option<()> {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if !tr.def_id.is_local() || tr.args.len() != 2 || tcx.def_span(id).from_expansion() {
        return None;
    }
    let ty::Adt(adt, args) = *tr.self_ty().kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Cow, adt.did()) || args.len() != 2 {
        return None;
    }
    // A type alias can expand to Cow but still take only one type argument.
    let hir::ItemKind::Impl(imp) = tcx.hir_expect_item(id.as_local()?).kind else { return None };
    if !matches!(imp.self_ty.kind,hir::TyKind::Path(hir::QPath::Resolved(None,p))
        if p.res==Res::Def(DefKind::Enum,adt.did()) && !p.span.from_expansion())
    {
        return None;
    }
    let ty::Param(subject) = *args.type_at(1).kind() else { return None };
    let ty::Param(element) = *tr.args[1].as_type()?.kind() else { return None };
    if subject.index == element.index {
        return None;
    }
    let mut methods = tcx.associated_items(id).in_definition_order();
    let m = methods.next()?;
    if methods.next().is_some() || tcx.def_kind(m.def_id) != DefKind::AssocFn {
        return None;
    }
    let local = m.def_id.as_local()?;
    let ck = tcx.typeck(local);
    let body = tcx.hir_body_owned_by(local);
    let [param] = body.params else { return None };
    let hir::PatKind::Binding(_, binding, _, None) = param.pat.kind else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    if !block.stmts.is_empty() {
        return None;
    }
    let tail = block.expr?;
    let ExprKind::Call(ctor, [build]) = tail.kind else { return None };
    let ExprKind::Call(method, [arg]) = build.kind else { return None };
    let ExprKind::Path(q) = arg.kind else { return None };
    if ck.qpath_res(&q, arg.hir_id) != Res::Local(binding)
        || [tail, ctor, build, method, arg]
            .into_iter()
            .any(|e| e.span.from_expansion() || !ck.expr_adjustments(e).is_empty())
    {
        return None;
    }
    let ty::FnDef(c, _) = *ck.expr_ty(ctor).kind() else { return None };
    let ty::FnDef(f, params) = *ck.expr_ty(method).kind() else { return None };
    let params = params.skip_binder();
    if !matches!(tcx.def_kind(c), DefKind::Ctor(..))
        || tcx.parent(tcx.parent(c)) != adt.did()
        || tcx.item_name(tcx.parent(c)).as_str() != "Owned"
        || Some(f) != m.trait_item_def_id()
        || params.type_at(1) != tr.args.type_at(1)
    {
        return None;
    }
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args: projection, .. }) = *params.type_at(0).kind()
    else {
        return None;
    };
    if projection.len() != 1
        || projection.type_at(0) != args.type_at(1)
        || tcx.trait_of_assoc(def_id)? != tcx.trait_of_assoc(tcx.get_diagnostic_item(sym::to_owned_method)?)?
        || tcx.item_name(def_id).as_str() != "Owned"
    {
        return None;
    }
    // Require both direct clauses. A bound on a user-defined subtrait
    // can also expose the same associated type through a supertrait.
    let mut borrowed = false;
    let mut owned = false;
    let to_owned = tcx.trait_of_assoc(def_id)?;
    for (raw, span) in tcx.explicit_clauses_of(id).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id)) {
        if span.from_expansion() {
            return None;
        }
        if let Some(bound) = raw.skip_norm_wip().as_trait_clause().and_then(|p| p.no_bound_vars()) {
            let b = bound.trait_ref;
            borrowed |= b.def_id == to_owned && b.self_ty() == args.type_at(1);
            owned |= b.def_id == tr.def_id && b.self_ty() == params.type_at(0) && b.args[1] == tr.args[1];
        }
    }
    if !borrowed || !owned {
        return None;
    }
    println!(
        "cow_owner\t{}\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_span(id)),
        tcx.def_path(tr.def_id).to_string_no_crate_verbose(),
        subject.name,
        element.name,
        tcx.item_name(f)
    );
    Some(())
}
