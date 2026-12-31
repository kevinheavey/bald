//! A shared slice is reinterpreted only after the caller has initialized
//! every element. Check the actual language item and both pointer types.
use super::{DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, box_slice, hir, location, ty};

// A dependency or local alias called 'core' must not supply a different
// constructor. Check every resolved operation in the emitted helper.
fn helper<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let ExprKind::Call(f, [data, len]) = e.kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
    if id.krate != core || tcx.def_path(id).to_string_no_crate_verbose() != "::slice::raw::from_raw_parts" {
        return None;
    }
    let receiver = |call: &'tcx hir::Expr<'tcx>, name: &str| {
        let ExprKind::MethodCall(_, arg, [], _) = call.kind else { return None };
        let method = ck.type_dependent_def_id(call.hir_id)?;
        (method.krate == core
            && tcx.item_name(method).as_str() == name
            && matches!(tcx.assoc_parent(method), Some((_, DefKind::Impl { of_trait: false }))))
        .then_some(arg)
    };
    let ptr = receiver(receiver(data, "cast")?, "as_ptr")?;
    let count = receiver(len, "len")?;
    if box_slice::binding(ck, ptr)? != box_slice::binding(ck, count)? {
        return None;
    }
    println!("initialized_helper\t{}", location(tcx, f.span));
    Some(())
}

pub fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    use hir::Mutability::Not;
    let (arg, casts) = match e.kind {
        ExprKind::Call(_, [_, _])
            if tcx.opt_item_name(owner.to_def_id()).is_some_and(|n| n.as_str() == "__iv")
                && tcx.parent(owner.to_def_id()).is_crate_root() =>
        {
            return helper(tcx, ck, e);
        }
        ExprKind::AddrOf(rustc_ast::BorrowKind::Ref, Not, value) => {
            let ExprKind::Unary(hir::UnOp::Deref, outer) = value.kind else { return None };
            let ExprKind::Cast(inner, _) = outer.kind else { return None };
            let ExprKind::Cast(arg, _) = inner.kind else { return None };
            if [e, value, outer, inner, arg].iter().any(|x| x.span.from_expansion()) {
                return None;
            }
            (arg, Some((inner, outer)))
        }
        ExprKind::Call(f, [arg]) => {
            let ExprKind::Path(ref path) = f.kind else { return None };
            let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
            if !id.is_local() || tcx.item_name(id).as_str() != "__iv" || !tcx.parent(id).is_crate_root() {
                return None;
            }
            (arg, None)
        }
        _ => return None,
    };
    let ty::Ref(_, source, Not) = *ck.expr_ty(arg).kind() else { return None };
    let ty::Ref(_, destination, Not) = *ck.expr_ty(e).kind() else { return None };
    let ty::Slice(slot) = *source.kind() else { return None };
    let ty::Slice(element) = *destination.kind() else { return None };
    if ty::Ty::new_maybe_uninit(tcx, element) != slot {
        return None;
    }
    // Require a direct local (including parameters). The helper must
    // borrow the original slice and must not evaluate a producer again.
    let binding = box_slice::binding(ck, arg)?;
    let start = location(tcx, e.span);
    let local = location(tcx, tcx.hir_span(binding));
    if let Some((inner, outer)) = casts {
        if !matches!(*ck.expr_ty(inner).kind(), ty::RawPtr(t, Not) if t == source)
            || !matches!(*ck.expr_ty(outer).kind(), ty::RawPtr(t, Not) if t == destination)
            || !ck.expr_adjustments(inner).is_empty()
            || !ck.expr_adjustments(outer).is_empty()
        {
            return None;
        }
        println!(
            "initialized_slice\t{start}\t{}\t{}\t{}\t{local}\t{element:?}",
            location(tcx, e.span.shrink_to_hi()),
            location(tcx, arg.span),
            location(tcx, arg.span.shrink_to_hi())
        );
    } else {
        println!("initialized_result\t{start}\t{local}\t{element:?}");
    }
    Some(())
}

// Check a complete conversion function. The only permitted original
// operation on the slice is core::ptr::from_{ref,mut}; the only use of
// its result is the raw slice cast followed by a borrow.
pub(super) fn view<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Block(body, None) = expr.kind else { return None };
    if !matches!(tcx.def_kind(owner), DefKind::Fn)
        || tcx.hir_body_owned_by(owner).value.hir_id != expr.hir_id
        || body.span.from_expansion()
        || !matches!(body.stmts.len(), 1 | 2)
    {
        return None;
    }
    let sig = tcx.fn_sig(owner).instantiate_identity().skip_binder();
    let [from] = sig.inputs() else { return None };
    let ty::Ref(a, src, m) = *from.kind() else { return None };
    let ty::Ref(b, dst, n) = *sig.output().kind() else { return None };
    let ty::Slice(source) = *src.kind() else { return None };
    let ty::Slice(dest) = *dst.kind() else { return None };
    if a != b || m != n || sig.abi() != rustc_abi::ExternAbi::Rust {
        return None;
    }
    let (direction, element) = if ty::Ty::new_maybe_uninit(tcx, source) == dest {
        ("as_uninit", source)
    } else if ty::Ty::new_maybe_uninit(tcx, dest) == source {
        ("assume_init", dest)
    } else {
        return None;
    };
    if sig.safety().is_safe() && (m.is_mut() || direction == "assume_init") {
        return None;
    }
    let [param] = tcx.hir_body_owned_by(owner).params else { return None };
    let bound = |pat: &hir::Pat<'tcx>| {
        let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = pat.kind else { return None };
        Some(id)
    };
    let arg = bound(param.pat)?;
    let stmt = |s: &hir::Stmt<'tcx>| {
        let hir::StmtKind::Let(local) = s.kind else { return None };
        if local.ty.is_some() || local.els.is_some() || local.span.from_expansion() {
            return None;
        }
        Some((bound(local.pat)?, local.init?))
    };
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let is_core = |f: &hir::Expr<'tcx>, path: &str| {
        let ExprKind::Path(ref q) = f.kind else { return false };
        matches!(ck.qpath_res(q,f.hir_id),Res::Def(DefKind::Fn,id) if id.krate==core
            && tcx.def_path(id).to_string_no_crate_verbose()==path)
    };
    let method = |e: &'tcx hir::Expr<'tcx>, name: &str| {
        let ExprKind::MethodCall(_, operand, [], _) = e.kind else { return None };
        let id = ck.type_dependent_def_id(e.hir_id)?;
        (id.krate == core
            && tcx.item_name(id).as_str() == name
            && matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false }))))
        .then_some(operand)
    };
    let ptr = |e: &'tcx hir::Expr<'tcx>, pointee: ty::Ty<'tcx>| matches!(ck.expr_ty(e).kind(),ty::RawPtr(inner,k) if *inner==pointee && *k==m);
    let ExprKind::Block(tail, None) = body.expr?.kind else { return None };
    if !tail.stmts.is_empty() || !matches!(tail.rules, hir::BlockCheckMode::UnsafeBlock(_)) {
        return None;
    }
    let result = tail.expr?;
    let binding = |e| box_slice::binding(ck, e);
    let phase = match body.stmts {
        [first] => {
            let (data, cast) = stmt(first)?;
            let ExprKind::Cast(address, _) = cast.kind else { return None };
            let ExprKind::Call(f, [input]) = address.kind else { return None };
            let ExprKind::AddrOf(hir::BorrowKind::Ref, kind, read) = result.kind else { return None };
            let ExprKind::Unary(hir::UnOp::Deref, use_site) = read.kind else { return None };
            if !is_core(f, if m.is_mut() { "::ptr::from_mut" } else { "::ptr::from_ref" })
                || kind != m
                || binding(input)? != arg
                || binding(use_site)? != data
                || !ptr(address, src)
                || !ptr(cast, dst)
                || ck.expr_ty(read) != dst
                || [cast, address, input, result, read, use_site].iter().any(|e| e.span.from_expansion())
            {
                return None;
            }
            "original"
        }
        [first, second] => {
            let (size, len) = stmt(first)?;
            let (data, cast) = stmt(second)?;
            let address = method(cast, "cast")?;
            let ExprKind::Call(f, [p, count]) = result.kind else { return None };
            if !is_core(f, if m.is_mut() { "::slice::raw::from_raw_parts_mut" } else { "::slice::raw::from_raw_parts" })
                || binding(method(len, "len")?)? != arg
                || binding(method(address, if m.is_mut() { "as_mut_ptr" } else { "as_ptr" })?)? != arg
                || binding(p)? != data
                || binding(count)? != size
                || !ptr(address, source)
                || !ptr(cast, dest)
                || !matches!(ck.expr_ty(result).kind(),ty::Ref(_,to,k) if *to==dst && *k==m)
            {
                return None;
            }
            "converted"
        }
        _ => return None,
    };
    let kind = if m.is_mut() { "mut" } else { "shared" };
    println!(
        "slice_view\t{phase}\t{}\t{}\t{}\t{kind}\t{direction}\t{element}",
        location(tcx, body.span),
        location(tcx, body.span.shrink_to_hi()),
        tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose()
    );
    Some(())
}

// Do not rely on the method's spelling or on the visibility of core in
// the source crate. Check the selected implementation, adjusted inputs
// and output before and after inserting the private extension trait.
pub fn write_copy<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    use hir::Mutability::{Mut, Not};
    let (id, span) = match e.kind {
        ExprKind::MethodCall(seg, _, _, _) => (ck.type_dependent_def_id(e.hir_id)?, seg.ident.span),
        ExprKind::Call(f, _) => {
            let ExprKind::Path(ref path) = f.kind else { return None };
            let Res::Def(DefKind::Fn, id) = ck.qpath_res(path, f.hir_id) else { return None };
            (id, f.span)
        }
        _ => return None,
    };
    let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
    let name = tcx.item_name(id);
    if tcx.opt_item_name(owner.to_def_id()).is_some_and(|s| s.as_str() == "__rt_write_copy") {
        if id.krate != core || e.span.from_expansion() {
            return None;
        }
        match e.kind {
            ExprKind::MethodCall(..)
                if matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false }))) =>
            {
                ()
            }
            ExprKind::Call(..)
                if matches!(
                    tcx.def_path(id).to_string_no_crate_verbose().as_str(),
                    "::slice::raw::from_raw_parts" | "::slice::raw::from_raw_parts_mut"
                ) =>
            {
                ()
            }
            _ => return None,
        }
        println!("write_copy_helper\t{}\t{name}", location(tcx, span));
        return Some(());
    }
    let ExprKind::MethodCall(_, dst, [src], _) = e.kind else { return None };
    let state = match name.as_str() {
        "write_copy_of_slice"
            if id.krate == core && matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false }))) =>
        {
            "original"
        }
        "__rt_write_copy"
            if id.is_local()
                && tcx.trait_of_assoc(id).is_some_and(|d| {
                    d.is_local() && tcx.parent(d).is_crate_root() && tcx.item_name(d).as_str() == "__RtWriteCopy"
                }) =>
        {
            "translated"
        }
        _ => return None,
    };
    let ty::Ref(_, to, Mut) = *ck.expr_ty_adjusted(dst).kind() else { return None };
    let ty::Ref(_, from, Not) = *ck.expr_ty_adjusted(src).kind() else { return None };
    let ty::Ref(_, out, Mut) = *ck.expr_ty(e).kind() else { return None };
    let ty::Slice(element) = *from.kind() else { return None };
    let ty::Slice(slot) = *to.kind() else { return None };
    if slot != ty::Ty::new_maybe_uninit(tcx, element) || out != from {
        return None;
    }
    println!(
        "write_copy\t{state}\t{}\t{element:?}\t{:?}\t{:?}\t{:?}\t{:?}",
        location(tcx, span),
        ck.expr_ty(dst),
        ck.expr_ty(src),
        ck.expr_adjustments(dst),
        ck.expr_adjustments(src)
    );
    Some(())
}

// Rust has both scalar and slice versions of these methods. Only a
// resolved inherent call on the lang item's slice needs an extension.
// The adjusted input borrow and returned borrow must have the same kind.
pub(super) fn method<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
    def: hir::def_id::DefId,
) -> Option<()> {
    use ty::adjustment::{Adjust, AutoBorrow, DerefAdjustKind};
    let ExprKind::MethodCall(segment, receiver, [], _) = expr.kind else { return None };
    let name = segment.ident.name;
    let access = match name.as_str() {
        "assume_init_ref" => hir::Mutability::Not,
        "assume_init_mut" => hir::Mutability::Mut,
        _ => return None,
    };
    let item = tcx.lang_items().maybe_uninit()?;
    let ty::Ref(_, input, borrow) = *ck.expr_ty_adjusted(receiver).kind() else { return None };
    let ty::Slice(slot) = *input.kind() else { return None };
    let ty::Adt(wrapper, _) = *slot.kind() else { return None };
    if wrapper.did() != item
        || def.krate != item.krate
        || tcx.item_name(def) != name
        || !matches!(tcx.assoc_parent(def), Some((_, DefKind::Impl { of_trait: false })))
    {
        return None;
    }
    let at = location(tcx, segment.ident.span);
    let supported = matches!(*ck.expr_ty(expr).kind(), ty::Ref(_,result,kind)
        if kind==access && matches!(*result.kind(),ty::Slice(element)
            if ty::Ty::new_maybe_uninit(tcx,element)==slot))
        && borrow == access
        && ck.expr_ty(receiver).peel_refs() == input
        && ck
            .expr_adjustments(receiver)
            .iter()
            .all(|a| matches!(a.kind, Adjust::Deref(DerefAdjustKind::Builtin) | Adjust::Borrow(AutoBorrow::Ref(_))))
        && tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder().safety().is_unsafe()
        && tcx.hir_body_const_context(owner).is_none()
        && ![expr.span, segment.ident.span, receiver.span].iter().any(|s| s.from_expansion());
    if supported {
        println!("initialized_method\t{at}\t{name}");
    } else {
        println!("initialized_refuse\t{at}\t{name}");
    }
    Some(())
}
