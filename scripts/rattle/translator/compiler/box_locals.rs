//! Follow explicitly typed pointers from the final Box backwards. The
//! matching check runs on the tuple representation after the edit, too.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, box_slice, buffers, hir, location, ty};
use hir::{Mutability::Mut, def_id::DefId};
use rustc_span::Span;

struct Local<'tcx> {
    id: hir::HirId,
    annotation: Span,
    init: &'tcx hir::Expr<'tcx>,
    element: ty::Ty<'tcx>,
}

fn local<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    use_site: &'tcx hir::Expr<'tcx>,
    after: bool,
) -> Option<Local<'tcx>> {
    let id = box_slice::binding(ck, use_site)?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(id) else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = decl.pat.kind else { return None };
    let (annotation, init) = (decl.ty?.span, decl.init?);
    if binding != id
        || id.owner != use_site.hir_id.owner
        || decl.els.is_some()
        || [decl.span, annotation, init.span, use_site.span].iter().any(|s| s.from_expansion())
        || !ck.node_types().contains_key(init.hir_id)
        || !ck.expr_adjustments(use_site).is_empty()
        || ck.expr_ty_adjusted(init) != ck.expr_ty(use_site)
    {
        return None;
    }
    let pointer = ck.expr_ty(use_site);
    let element = if after {
        let ty::Tuple(fields) = *pointer.kind() else { return None };
        let [ptr, len] = fields.as_slice() else { return None };
        let ty::RawPtr(t, Mut) = *ptr.kind() else { return None };
        if *len != tcx.types.usize {
            return None;
        }
        t
    } else {
        let ty::RawPtr(slice, Mut) = *pointer.kind() else { return None };
        let ty::Slice(t) = *slice.kind() else { return None };
        t
    };
    Some(Local { id, annotation, init, element })
}

fn path<'tcx>(ck: &TypeckResults<'tcx>, f: &'tcx hir::Expr<'tcx>) -> Option<(DefKind, DefId)> {
    let ExprKind::Path(ref path) = f.kind else { return None };
    let Res::Def(kind, id) = ck.qpath_res(path, f.hir_id) else { return None };
    (!f.span.from_expansion()).then_some((kind, id))
}

fn helper<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, f: &'tcx hir::Expr<'tcx>, name: &str) -> Option<()> {
    let (DefKind::Fn, id) = path(ck, f)? else { return None };
    let module = tcx.parent(id);
    (id.is_local()
        && tcx.item_name(id).as_str() == name
        && tcx.opt_item_name(module)?.as_str() == "__rt_wide"
        && tcx.parent(module).is_crate_root())
    .then_some(())
}

fn range(tcx: TyCtxt<'_>, span: Span) -> String {
    format!("{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi()))
}

fn offset(tcx: TyCtxt<'_>, span: Span) -> Option<usize> {
    location(tcx, span).rsplit_once(':')?.1.parse().ok()
}

fn record(tcx: TyCtxt<'_>, span: Span, op: &str, signature: &str, after: bool) {
    if after {
        println!("boxed_result\t{}\t{op}\t{signature}", location(tcx, span));
    } else {
        println!("boxed_call\t{}\t{signature}\t{op}", range(tcx, span));
    }
}

fn typed(tcx: TyCtxt<'_>, local: &Local<'_>, consumer: Span) {
    println!(
        "boxed_type\t{}\t{:?}\t{}\t{:?}",
        range(tcx, local.annotation),
        local.id,
        location(tcx, consumer),
        local.element
    );
}

// The cast must preserve the number of elements. It is the existing
// unsafe Box::from_raw caller that is responsible for the target layout.
fn retype<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, dest: &Local<'tcx>, after: bool) -> Option<()> {
    let (arg, cast) = match dest.init.kind {
        ExprKind::Cast(arg, _) if !after => (arg, dest.init.span),
        ExprKind::Call(f, [arg]) if after => {
            helper(tcx, ck, f, "_bc")?;
            (arg, f.span)
        }
        _ => return None,
    };
    let source = local(tcx, ck, arg, after)?;
    let ExprKind::Call(f, [data]) = source.init.kind else { return None };
    if !ck.expr_adjustments(data).is_empty() || data.span.from_expansion() {
        return None;
    }
    let ty::Slice(element) = *buffers::boxed(tcx, ck.expr_ty(data))?.kind() else { return None };
    if element != source.element {
        return None;
    }
    if after {
        helper(tcx, ck, f, "__ib")?;
    } else {
        let (DefKind::AssocFn, id) = path(ck, f)? else { return None };
        let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
        if tcx.item_name(id).as_str() != "into_raw" || !tcx.type_of(imp).instantiate_identity().skip_norm_wip().is_box()
        {
            return None;
        }
        typed(tcx, &source, cast);
    }
    let sig = format!(
        "{element:?} -> {:?} via {},{}",
        dest.element,
        offset(tcx, source.annotation)?,
        offset(tcx, dest.annotation)?
    );
    record(tcx, f.span, "__ib", &sig, after);
    record(tcx, cast, "_bc", &sig, after);
    Some(())
}

// Preserve the original construction of a mutable reference before its
// immediate decay to a raw slice. Never keep the reference in a local.
fn from_parts<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, dest: &Local<'tcx>, after: bool) -> Option<()> {
    let call = match dest.init.kind {
        ExprKind::Block(b, None) if b.stmts.is_empty() => b.expr?,
        _ => dest.init,
    };
    let ExprKind::Call(f, [_, _]) = call.kind else { return None };
    if call.span.from_expansion() {
        return None;
    }
    if after {
        helper(tcx, ck, f, "__rp")?;
    } else {
        let (DefKind::Fn, id) = path(ck, f)? else { return None };
        let ty::Ref(_, value, Mut) = *ck.expr_ty(call).kind() else { return None };
        if id.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
            || tcx.def_path(id).to_string_no_crate_verbose() != "::slice::raw::from_raw_parts_mut"
            || !matches!(value.kind(), ty::Slice(t) if *t == dest.element)
        {
            return None;
        }
    }
    let sig = format!("{:?} via {}", dest.element, offset(tcx, dest.annotation)?);
    record(tcx, f.span, "__rp", &sig, after);
    Some(())
}

pub fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    callee: Span,
    arg: &'tcx hir::Expr<'tcx>,
    element: ty::Ty<'tcx>,
    after: bool,
) -> Option<()> {
    let dest = local(tcx, ck, arg, after)?;
    if dest.element != element {
        return None;
    }
    retype(tcx, ck, &dest, after).or_else(|| from_parts(tcx, ck, &dest, after))?;
    if !after {
        typed(tcx, &dest, callee);
        record(tcx, callee, "__ob", &format!("{element:?}"), false);
    }
    Some(())
}
