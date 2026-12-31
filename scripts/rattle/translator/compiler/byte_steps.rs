//! A byte step is an operation on the address of a pointer. For a
//! sized pointee there is no slice length or vtable to restore.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, projection, ty};
use rustc_span::sym;

fn inherent<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>, name: &str) -> bool {
    ck.type_dependent_def_id(e.hir_id).is_some_and(|id| {
        tcx.get_diagnostic_item(sym::From).is_some_and(|def| def.krate == id.krate)
            && tcx.item_name(id).as_str() == name
            && matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false })))
    })
}

fn byte_pointer(t: ty::Ty<'_>, qualifier: hir::Mutability) -> bool {
    matches!(*t.kind(), ty::RawPtr(inner, m) if m == qualifier && matches!(*inner.kind(), ty::Uint(ty::UintTy::U8)))
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let ExprKind::MethodCall(seg, recv, args, _) = e.kind else { return };
    let name = seg.ident.name.as_str();
    let (state, op, start, input) = match name {
        "wrapping_byte_add" | "wrapping_byte_sub" | "wrapping_byte_offset" if args.len() == 1 => {
            if !inherent(tcx, ck, e, name) || !matches!(ck.expr_ty_adjusted(recv).kind(), ty::RawPtr(..)) {
                if !seg.ident.span.from_expansion() {
                    println!("byte_step_other\t{}", location(tcx, seg.ident.span));
                }
                return;
            }
            ("original", name.trim_start_matches("wrapping_byte_"), seg.ident.span, recv)
        }
        "cast" if args.is_empty() => {
            let ExprKind::MethodCall(step, bytes, [_], _) = recv.kind else { return };
            let op = match step.ident.name.as_str() {
                "wrapping_add" => "add",
                "wrapping_sub" => "sub",
                "wrapping_offset" => "offset",
                _ => return,
            };
            let ExprKind::Cast(input, _) = bytes.kind else { return };
            let ty::RawPtr(_, qualifier) = *ck.expr_ty(input).kind() else { return };
            if !inherent(tcx, ck, recv, step.ident.name.as_str())
                || !inherent(tcx, ck, e, "cast")
                || !byte_pointer(ck.expr_ty(bytes), qualifier)
                || !byte_pointer(ck.expr_ty(recv), qualifier)
                || !ck.expr_adjustments(bytes).is_empty()
                || !ck.expr_adjustments(recv).is_empty()
            {
                return;
            }
            ("chain", op, step.ident.span, input)
        }
        _ => return,
    };
    let output = ck.expr_ty(e);
    let ty::RawPtr(target, qualifier) = *output.kind() else { return };
    let env = ty::TypingEnv::post_analysis(tcx, e.hir_id.owner.def_id);
    if !target.is_sized(tcx, env)
        || ck.expr_ty(input) != output
        || !ck.expr_adjustments(input).is_empty()
        || start.from_expansion()
        || e.span.from_expansion()
        || input.span.from_expansion()
    {
        if state == "original" {
            println!("byte_step_block\t{}", location(tcx, start));
        }
        return;
    }
    let kind = if qualifier.is_mut() { "mut" } else { "const" };
    println!(
        "byte_step\t{state}\t{op}\t{kind}\t{:?}\t{}\t{}\t{}",
        projection::fingerprint(tcx, &output),
        location(tcx, start),
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi())
    );
}
