//! A one-parameter closure returning a copied scalar from a borrowed
//! lookup. Check the concrete method and its type arguments independently
//! in the real program and in the isolated code-generation controls.
use super::*;
use hir::Mutability::Not;
use hir::def_id::DefId;
use rustc_middle::mir::{self, Local, Operand, Place, StatementKind, TerminatorKind};
use ty::{GenericArgsRef, Ty};

struct Query<'tcx> {
    method: DefId,
    args: GenericArgsRef<'tcx>,
    argument: Span,
    item: Ty<'tcx>,
    map: Ty<'tcx>,
    value: Ty<'tcx>,
    extra: bool,
    argument_id: hir::HirId,
}

fn option<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(def, args) = t.kind() else { return None };
    (Some(def.did()) == tcx.lang_items().option_type()).then(|| args.type_at(0))
}

fn classify<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, control: bool) -> Option<Query<'tcx>> {
    let body = tcx.hir_body_owned_by(id);
    let expr = if control {
        let ExprKind::Block(block, _) = body.value.kind else { return None };
        if !block.stmts.is_empty() {
            return None;
        }
        block.expr?
    } else {
        let hir::Node::Expr(c) = tcx.hir_node_by_def_id(id) else {
            return None;
        };
        let ExprKind::Closure(cl) = c.kind else {
            return None;
        };
        if cl.kind != hir::ClosureKind::Closure
            || !matches!(cl.capture_clause, hir::CaptureBy::Ref)
            || body.params.len() != 1
            || c.span.from_expansion()
        {
            return None;
        }
        body.value
    };
    let ExprKind::MethodCall(copy, call, [], _) = expr.kind else {
        return None;
    };
    let ExprKind::MethodCall(method, receiver, [argument], _) = call.kind else {
        return None;
    };
    if copy.ident.name.as_str() != "copied"
        || !copy.args().is_empty()
        || !method.args().is_empty()
        || [expr.span, call.span, receiver.span, argument.span].iter().any(|s| s.from_expansion())
    {
        return None;
    }
    if !control && !matches!(receiver.kind, ExprKind::Field(..)) {
        return None;
    }
    let ck = tcx.typeck(id);
    let (extra, query) = match argument.kind {
        ExprKind::AddrOf(hir::BorrowKind::Ref, Not, x) => (true, x),
        _ => (false, argument),
    };
    let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = body.params.last()?.pat.kind else {
        return None;
    };
    if box_slice::binding(ck, query)? != binding || query.span.from_expansion() {
        return None;
    }
    let erase = |e: &hir::Expr<'_>| tcx.erase_and_anonymize_regions(ck.expr_ty(e));
    let reference = erase(query);
    let ty::Ref(_, item, Not) = *reference.kind() else {
        return None;
    };
    if !(item.is_str() || matches!(item.kind(),ty::Slice(x) if *x==tcx.types.u8)) {
        return None;
    }
    let map = erase(receiver);
    let ty::Adt(adt, params) = *map.kind() else {
        return None;
    };
    let method = ck.type_dependent_def_id(call.hir_id)?;
    let copy = ck.type_dependent_def_id(expr.hir_id)?;
    if !matches!(tcx.assoc_parent(method), Some((_, DefKind::Impl { of_trait: false })))
        || method.is_local()
        || method.krate != adt.did().krate
        || !tcx.extern_crate(method.krate).is_some_and(|path| path.is_direct())
        || ty::InstanceKind::Item(method).requires_caller_location(tcx)
        || copy.krate != tcx.lang_items().option_type()?.krate
        || tcx.trait_of_assoc(copy).is_some()
    {
        return None;
    }
    let value = option(tcx, erase(expr))?;
    if !matches!(value.kind(), ty::Uint(_) | ty::Int(_))
        || !matches!(option(tcx,erase(call))?.kind(),ty::Ref(_,v,Not) if *v==value)
        || !params.types().any(|t| t == reference)
        || !params.types().any(|t| t == value)
        || !ck.expr_adjustments(call).is_empty()
        || !ck.expr_adjustments(expr).is_empty()
    {
        return None;
    }
    let args = tcx.erase_and_anonymize_regions(ck.node_args(call.hir_id));
    let (&end, rest) = args.split_last()?;
    if rest != &params[..] || end.as_type()? != if extra { reference } else { item } {
        return None;
    }
    let sig = tcx.fn_sig(method).instantiate(tcx, args).skip_norm_wip().skip_binder();
    let [a, b] = sig.inputs() else {
        return None;
    };
    if !matches!(a.kind(),ty::Ref(_,t,Not) if *t==map)
        || !matches!(b.kind(),ty::Ref(_,t,Not) if Some(*t)==end.as_type())
        || !sig.safety().is_safe()
        || sig.c_variadic()
    {
        return None;
    }
    Some(Query { method, args, argument: argument.span, argument_id: argument.hir_id, item, map, value, extra })
}

pub(super) fn inspect(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<()> {
    let control = if tcx.def_kind(id) == DefKind::Closure {
        false
    } else if tcx.def_kind(id) == DefKind::Fn
        && tcx.parent(id.to_def_id()).is_crate_root()
        && matches!(tcx.item_name(id).as_str(), "__bald_original" | "__bald_borrowed")
    {
        true
    } else {
        return None;
    };
    let q = classify(tcx, id, control)?;
    if control && (tcx.item_name(id).as_str() == "__bald_borrowed") != q.extra {
        return None;
    }
    let map = ty::print::with_no_trimmed_paths!(format!("{}", q.map));
    let fingerprint = projection::fingerprint(tcx, &((q.method, q.args), (q.map, q.item, q.value)));
    let origin = if control { "control" } else { "closure" };
    let stage = if q.extra { "borrowed" } else { "direct" };
    // Library and test binaries have distinct crate hashes. Match the
    // local owner path and exact input span across these configurations.
    // The before/after MIR inventory in each mode keeps its complete hash.
    println!(
        "query_ref\t{origin}\t{stage}\t{}\t{}\t{}\t{map}\t{}\t{}\t{fingerprint:?}",
        tcx.def_path(id.to_def_id()).to_string_no_crate_verbose(),
        location(tcx, q.argument),
        tcx.item_name(q.method),
        q.item,
        q.value
    );
    Some(())
}

pub(super) fn canonicalize<'tcx>(tcx: TyCtxt<'tcx>, id: LocalDefId, body: &mut mir::Body<'tcx>) -> Option<()> {
    let q = classify(tcx, id, false)?;
    if !q.extra
        || body.arg_count != 2
        || body.source_scopes.iter().any(|s| s.inlined.is_some())
        || body.basic_blocks.len() != 3
    {
        return None;
    }
    let key = Local::from_usize(2);
    let [start, _, end] = &mut body.basic_blocks.as_mut_preserves_cfg().raw[..] else {
        return None;
    };
    let TerminatorKind::Call { func, args, .. } = &mut start.terminator_mut().kind else { return None };
    if func.const_fn_def() != Some((q.method, q.args)) || args.len() != 2 {
        return None;
    }
    let Operand::Move(temp) = args[1].node else {
        return None;
    };
    let temp = temp.as_local()?;
    if temp.as_usize() <= body.arg_count
        || !matches!(body.local_decls[temp].ty.kind(),ty::Ref(_,t,Not) if *t==body.local_decls[key].ty)
    {
        return None;
    }
    args[1].node = Operand::Move(Place::from(key));
    let borrow = start.statements.last()?;
    let StatementKind::Assign(pair) = &borrow.kind else {
        return None;
    };
    if pair.0.as_local() != Some(temp)
        || !matches!(pair.1,mir::Rvalue::Ref(_,mir::BorrowKind::Shared,p) if p.as_local()==Some(key))
    {
        return None;
    }
    start.statements.pop();
    if start.statements.last().is_some_and(|live| matches!(live.kind,StatementKind::StorageLive(l) if l==temp)) {
        if !matches!(end.statements.first()?.kind,StatementKind::StorageDead(l) if l==temp) {
            return None;
        }
        start.statements.pop();
        end.statements.remove(0);
    }
    let mut changed = false;
    projection::compare_calls(tcx, body, |(def, sub), _| {
        if (def, sub) != (q.method, q.args) || changed {
            return None;
        }
        let mut args = sub.to_vec();
        *args.last_mut()? = q.item.into();
        changed = true;
        Some((def, tcx.mk_args(&args)))
    });
    if !changed {
        return None;
    }
    projection::remove_temporary(tcx, body, temp)
}

pub(super) fn borrow_id(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<hir::HirId> {
    let call = classify(tcx, owner, false)?;
    call.extra.then_some(call.argument_id)
}
