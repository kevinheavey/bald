//! Convert only a standard Box<[T], Global> consuming TryInto call and
//! the two inherent Cell methods on an actual mutable slice binding.
//! After rewriting, check the helper definition and the same receiver,
//! element, length, error type and binding again.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, box_slice, hir, location, ty};
use hir::{Mutability, def_id::DefId};
use rustc_span::sym;

fn helper(tcx: TyCtxt<'_>, id: DefId, path: &str) -> bool {
    !id.is_local()
        && tcx.crate_name(id.krate).as_str() == "rt_buf"
        && tcx.def_path(id).to_string_no_crate_verbose() == path
}

pub(super) fn boxed<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *ty.kind() else { return None };
    if !adt.is_box() || args.len() != 2 {
        return None;
    }
    let ty::Adt(global, _) = *args.type_at(1).kind() else { return None };
    (global.did().krate == adt.did().krate
        && tcx.def_path(global.did()).to_string_no_crate_verbose() == "::alloc::Global")
        .then_some(args.type_at(0))
}

fn array<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, method: DefId) -> Option<()> {
    let ExprKind::MethodCall(segment, input, [], _) = e.kind else { return None };
    if segment.ident.span.from_expansion() || segment.args.is_some() || !ck.expr_adjustments(input).is_empty() {
        return None;
    }
    let tr = tcx.trait_of_assoc(method)?;
    let record = if tcx.is_diagnostic_item(sym::TryInto, tr) && tcx.item_name(method) == sym::try_into {
        "buffer_array"
    } else if helper(tcx, method, "::ToArray::__rt_arr") {
        "buffer_array_result"
    } else {
        return None;
    };
    let source = ck.expr_ty(input);
    let ty::Slice(elem) = *boxed(tcx, source)?.kind() else { return None };
    let ty::Adt(result, args) = *ck.expr_ty(e).kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Result, result.did()) || args.type_at(1) != source {
        return None;
    }
    let ty::Array(next, n) = *boxed(tcx, args.type_at(0))?.kind() else { return None };
    if elem != next {
        return None;
    }
    let start = location(tcx, segment.ident.span);
    println!("{record}\t{start}\t{elem:?}\t{n:?}");
    Some(())
}

fn cell<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, name: &str) -> Option<()> {
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    let ty::Adt(adt, _) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return None };
    (tcx.is_diagnostic_item(sym::Cell, adt.did()) && adt.did().krate == id.krate && tcx.item_name(id).as_str() == name)
        .then_some(())
}

fn cells<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    call: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = call.kind else { return None };
    let ExprKind::Path(ref path) = f.kind else { return None };
    if [call, f, arg].iter().any(|expr| expr.span.from_expansion()) {
        return None;
    }
    let local = box_slice::binding(ck, arg)?;
    let ty::Ref(_, input, Mutability::Mut) = *ck.expr_ty(arg).kind() else { return None };
    let ty::Slice(elem) = *input.kind() else { return None };
    let ty::Ref(_, param, Mutability::Mut) = *ck.expr_ty_adjusted(arg).kind() else { return None };
    let ty::Ref(_, output, Mutability::Not) = *ck.expr_ty(e).kind() else { return None };
    let ty::Slice(item) = *output.kind() else { return None };
    let ty::Adt(adt, args) = *item.kind() else { return None };
    if input != param || !tcx.is_diagnostic_item(sym::Cell, adt.did()) || args.type_at(0) != elem {
        return None;
    }
    let start = location(tcx, e.span);
    let binding = location(tcx, tcx.hir_span(local));
    match ck.qpath_res(path, f.hir_id) {
        Res::Def(DefKind::AssocFn, id) if e.hir_id != call.hir_id => {
            cell(tcx, id, "from_mut")?;
            let ty::Ref(_, source, Mutability::Not) = *ck.expr_ty(call).kind() else { return None };
            let ty::Adt(wrapper, wrapped) = *source.kind() else { return None };
            if wrapper != adt || wrapped.type_at(0) != input {
                return None;
            }
            println!(
                "buffer_cells\t{start}\t{binding}\t{elem:?}\t{}\t{}\t{}",
                location(tcx, arg.span),
                location(tcx, arg.span.shrink_to_hi()),
                location(tcx, e.span.shrink_to_hi())
            );
        }
        Res::Def(DefKind::Fn, id) if e.hir_id == call.hir_id && helper(tcx, id, "::view") => {
            println!("buffer_cells_result\t{start}\t{binding}\t{elem:?}");
        }
        _ => return None,
    }
    Some(())
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    if e.span.from_expansion() {
        return None;
    }
    match e.kind {
        ExprKind::MethodCall(segment, arg, [], _) => {
            let method = ck.type_dependent_def_id(e.hir_id)?;
            match segment.ident.name.as_str() {
                "try_into" | "__rt_arr" => array(tcx, ck, e, method),
                "as_slice_of_cells" if segment.args.is_none() && !segment.ident.span.from_expansion() => {
                    cell(tcx, method, "as_slice_of_cells")?;
                    cells(tcx, ck, e, arg)
                }
                _ => None,
            }
        }
        ExprKind::Call(_, [_]) => cells(tcx, ck, e, e),
        _ => None,
    }
}
