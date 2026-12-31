//! A direct handoff of a whole slice allocation into or out of Global's Box.
//! Resolve the producer and consumer separately. Repeated or escaped raw
//! locals cannot change representation, even in a closure or macro.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, hir, location, ty};

pub(super) fn binding<'tcx>(ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<hir::HirId> {
    let ExprKind::Path(ref path) = e.kind else { return None };
    let Res::Local(local) = ck.qpath_res(path, e.hir_id) else { return None };
    Some(local)
}

fn raw_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<(hir::HirId, rustc_span::Span)> {
    let local = binding(ck, arg)?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = decl.pat.kind else { return None };
    if id != local
        || decl.ty.is_some()
        || decl.span.from_expansion()
        || local.owner != arg.hir_id.owner
        || !ck.node_types().contains_key(decl.init?.hir_id)
    {
        return None;
    }
    let init = decl.init?;
    (ck.expr_ty(init) == ck.expr_ty(arg)).then_some(())?;
    Some((local, raw_parts(tcx, ck, init)?))
}

pub(super) fn raw_parts<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    init: &'tcx hir::Expr<'tcx>,
) -> Option<rustc_span::Span> {
    let ExprKind::Call(f, [_, _]) = init.kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
    if f.span.from_expansion()
        || init.span.from_expansion()
        || id.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
        || tcx.item_name(id).as_str() != "slice_from_raw_parts_mut"
        || tcx.item_name(tcx.parent(id)).as_str() != "ptr"
        || !tcx.parent(tcx.parent(id)).is_crate_root()
    {
        return None;
    }
    Some(f.span)
}

// Discard the metadata only if a thin pointer cast does so at
// this very expression. Match the source and destination of the cast again
// after the edit. A wide result stored, passed or inspected elsewhere has
// no such witness.
fn thin<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let receiver = match e.kind {
        ExprKind::MethodCall(segment, receiver, [], _) if segment.ident.name.as_str() == "cast" => receiver,
        ExprKind::Cast(receiver, _) => receiver,
        _ => return None,
    };
    let ExprKind::Call(f, [arg]) = receiver.kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    let ty::Adt(adt, args) = *ck.expr_ty(arg).kind() else { return None };
    if !adt.is_box()
        || [e, receiver, f, arg].iter().any(|v| v.span.from_expansion())
        || !ck.expr_adjustments(arg).is_empty()
        || !ck.expr_adjustments(receiver).is_empty()
    {
        return None;
    }
    let ty::Slice(element) = *args.type_at(0).kind() else { return None };
    let ty::RawPtr(source, hir::Mutability::Mut) = *ck.expr_ty(receiver).kind() else { return None };
    let ty::RawPtr(target, hir::Mutability::Mut) = *ck.expr_ty(e).kind() else { return None };
    if matches!(e.kind, ExprKind::Cast(..)) {
        // Rust permits casts between wide pointers. Keep those out of
        // this path even if they change the slice element or its size.
        let env = ty::TypingEnv::post_analysis(tcx, e.hir_id.owner.def_id);
        if !target.is_sized(tcx, env) {
            return None;
        }
    } else {
        let cast = ck.type_dependent_def_id(e.hir_id)?;
        if cast.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
            || tcx.item_name(cast).as_str() != "cast"
            || !matches!(tcx.assoc_parent(cast), Some((_, DefKind::Impl { of_trait: false })))
        {
            return None;
        }
    }
    let Res::Def(kind, id) = ck.qpath_res(path, f.hir_id) else { return None };
    let start = location(tcx, f.span);
    if kind == DefKind::Fn
        && id.is_local()
        && tcx.item_name(id).as_str() == "__ix"
        && tcx.opt_item_name(tcx.parent(id)).is_some_and(|s| s.as_str() == "__rt_move_slice")
        && source == element
    {
        println!("boxed_result\t{start}\t__ix\t{element:?} -> {target:?}");
        return Some(());
    }
    if kind != DefKind::AssocFn
        || id.krate != adt.did().krate
        || tcx.item_name(id).as_str() != "into_raw"
        || source != args.type_at(0)
    {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    let ty::Adt(owner, parameters) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else {
        return None;
    };
    // The inherent Box::into_raw impl fixes the allocator to Global. Do
    // not consume a Box that would have to return a separate allocator.
    if owner != adt
        || parameters.len() != 2
        || parameters.type_at(1) != args.type_at(1)
        || tcx.generics_of(adt.did()).param_at(1, tcx).default_value(tcx)?.instantiate(tcx, args).skip_norm_wip()
            != args[1]
    {
        return None;
    }
    println!("boxed_call\t{start}\t{}\t{element:?} -> {target:?}\tthin", location(tcx, f.span.shrink_to_hi()));
    Some(())
}

// Box::leak also has an allocator-generic overload. Box<[T]> with
// exactly the standard Global allocator is the entire supported case.
// A coercion of a Box<[T; N]> or a method from an extension trait isn't
// evidence of a handoff of an already boxed slice.
fn leak<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    callee: &'tcx hir::Expr<'tcx>,
    arg: &'tcx hir::Expr<'tcx>,
    kind: DefKind,
    id: hir::def_id::DefId,
) -> Option<()> {
    let ty::Ref(_, target, hir::Mutability::Mut) = *ck.expr_ty(e).kind() else { return None };
    let ty::Slice(element) = target.kind() else { return None };
    let ty::Adt(adt, args) = *ck.expr_ty(arg).kind() else { return None };
    if !adt.is_box()
        || args.len() != 2
        || target != args.type_at(0)
        || !ck.expr_adjustments(arg).is_empty()
        || !ck.expr_adjustments(callee).is_empty()
    {
        return None;
    }
    // Refer to the default of the compiler's actual Box lang item. A
    // similarly named allocator is not interchangeable with Global.
    let default = tcx.generics_of(adt.did()).param_at(1, tcx).default_value(tcx)?;
    if default.instantiate(tcx, args).skip_norm_wip() != args[1] {
        return None;
    }
    let start = location(tcx, callee.span);
    if kind == DefKind::Fn && id.is_local() && tcx.item_name(id).as_str() == "_l" {
        let module = tcx.parent(id);
        if !module.is_crate_root()
            && tcx.parent(module).is_crate_root()
            && tcx.opt_item_name(module).is_some_and(|n| n.as_str() == "__rt_leak_slice")
        {
            println!("boxed_result\t{start}\t_l\t{element:?}");
            return Some(());
        }
    }
    if kind != DefKind::AssocFn || id.krate != adt.did().krate || tcx.item_name(id).as_str() != "leak" {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    if !tcx.type_of(imp).instantiate_identity().skip_norm_wip().is_box() {
        return None;
    }
    let ty::FnDef(def, sub) = *ck.expr_ty(callee).kind() else { return None };
    let sub = sub.no_bound_vars()?;
    if def != id || sub.len() != 3 || sub.type_at(0) != target || sub.type_at(1) != args.type_at(1) {
        return None;
    }
    println!("boxed_call\t{start}\t{}\t{element:?}\tleak", location(tcx, callee.span.shrink_to_hi()));
    Some(())
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    if matches!(e.kind, ExprKind::MethodCall(..) | ExprKind::Cast(..)) {
        return thin(tcx, ck, e);
    }
    if let Some(local) = binding(ck, e)
        && let ty::RawPtr(t, _) = ck.expr_ty(e).kind()
        && matches!(t.kind(), ty::Slice(_))
    {
        println!("slice_pointer_use\t{local:?}");
    }
    let ExprKind::Call(callee, [arg]) = e.kind else { return None };
    let ExprKind::Path(ref path) = callee.kind else { return None };
    if e.span.from_expansion() || callee.span.from_expansion() || arg.span.from_expansion() {
        return None;
    }
    let Res::Def(kind, id) = ck.qpath_res(path, callee.hir_id) else { return None };
    if matches!(kind, DefKind::AssocFn | DefKind::Fn)
        && tcx.opt_item_name(id).is_some_and(|name| matches!(name.as_str(), "leak" | "_l"))
    {
        return leak(tcx, ck, e, callee, arg, kind, id);
    }
    if kind == DefKind::AssocFn
        && tcx.item_name(id).as_str() == "into_raw"
        && let ty::RawPtr(t, hir::Mutability::Mut) = *ck.expr_ty(e).kind()
        && matches!(t.kind(), ty::Slice(_))
        && let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(id)
        && tcx.type_of(imp).instantiate_identity().skip_norm_wip().is_box()
    {
        // Match against the parent expression reported by thin(). The
        // entire slice pointer must have exactly one immediate consumer.
        println!("boxed_source\t{}", location(tcx, callee.span));
        return Some(());
    }
    let ty::Adt(adt, args) = *ck.expr_ty(e).kind() else { return None };
    if !adt.is_box() {
        return None;
    }
    let ty::Slice(element) = args.type_at(0).kind() else { return None };
    let start = location(tcx, callee.span);
    let end = location(tcx, callee.span.shrink_to_hi());
    if kind == DefKind::Fn
        && id.is_local()
        && tcx.parent(id).is_crate_root()
        && matches!(tcx.item_name(id).as_str(), "__ob" | "__om")
    {
        if tcx.item_name(id).as_str() == "__ob" {
            super::box_locals::inspect(tcx, ck, callee.span, arg, *element, true);
        }
        println!("boxed_result\t{start}\t{}\t{element:?}", tcx.item_name(id));
        return Some(());
    }
    if kind != DefKind::AssocFn || tcx.item_name(id).as_str() != "from_raw" || id.krate != adt.did().krate {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    if !tcx.type_of(imp).instantiate_identity().skip_norm_wip().is_box() {
        return None;
    }
    let result = args.type_at(0);
    match *ck.expr_ty(arg).kind() {
        ty::RawPtr(t, hir::Mutability::Mut) if t == result && ck.expr_adjustments(arg).is_empty() => {
            if let Some(span) = raw_parts(tcx, ck, arg) {
                println!(
                    "boxed_call\t{start}\t{end}\t{element:?}\tdirect\t{}\t{}",
                    location(tcx, span),
                    location(tcx, span.shrink_to_hi())
                );
                return Some(());
            }
            let Some((local, span)) = raw_local(tcx, ck, arg) else {
                return super::box_locals::inspect(tcx, ck, callee.span, arg, *element, false);
            };
            println!(
                "boxed_call\t{start}\t{end}\t{element:?}\t{local:?}\t{}\t{}",
                location(tcx, span),
                location(tcx, span.shrink_to_hi())
            );
        }
        ty::Ref(_, t, hir::Mutability::Mut) if t == result => {
            println!("boxed_call\t{start}\t{end}\t{element:?}");
        }
        _ => return None,
    }
    Some(())
}
