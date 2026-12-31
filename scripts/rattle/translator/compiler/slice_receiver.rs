//! An unsized receiver can be hidden under a generic blanket impl.
//! Only accept a single reborrow forwarded to a *different*, sized
//! receiver (&mut [T]) with a uniquely resolved local target.
use super::*;
use hir::def_id::DefId;
use rustc_span::SyntaxContext;
use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability, DerefAdjustKind};

pub(super) fn reborrow(ck: &TypeckResults<'_>, value: &hir::Expr<'_>) -> bool {
    matches!(ck.expr_adjustments(value),[a,b]
        if matches!(a.kind,Adjust::Deref(DerefAdjustKind::Builtin))
        && matches!(b.kind,Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Mut{..})))
        && ck.expr_ty_adjusted(value)==ck.expr_ty(value))
}

fn ordinary(tcx: TyCtxt<'_>, id: DefId) -> bool {
    id.is_local()
        && tcx.def_kind(id) == DefKind::AssocFn
        && !ty::InstanceKind::Item(id).requires_caller_location(tcx)
        && !tcx.is_const_fn(id)
        && tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder().safety().is_safe()
}

fn forwarding(tcx: TyCtxt<'_>, id: DefId) -> Option<DefId> {
    let imp = tcx.impl_of_assoc(id)?;
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    if !ordinary(tcx, id) || !matches!(tr.self_ty().kind(), ty::Param(_)) {
        return None;
    }
    let def = id.as_local()?;
    // In particular a deliberate inline(never) boundary is observable.
    if !tcx.hir_attrs(hir::HirId::make_owner(def)).is_empty() {
        return None;
    }
    let ck = tcx.typeck(def);
    let body = tcx.hir_body_owned_by(def);
    let [param] = body.params else { return None };
    let hir::PatKind::Binding(_, binding, _, None) = param.pat.kind else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let tail = block.expr?;
    let ExprKind::MethodCall(_, value, [], _) = tail.kind else { return None };
    let ExprKind::Path(q) = value.kind else { return None };
    if !block.stmts.is_empty()
        || tail.span.from_expansion()
        || value.span.from_expansion()
        || !ck.expr_adjustments(tail).is_empty()
        || !ck.expr_adjustments(body.value).is_empty()
        || ck.qpath_res(&q, value.hir_id) != Res::Local(binding)
        || !reborrow(ck, value)
        || !matches!(ck.expr_ty(value).kind(),ty::Ref(_,t,hir::Mutability::Mut) if *t==tr.self_ty())
    {
        return None;
    }
    let method = ck.type_dependent_def_id(tail.hir_id)?;
    let args = ck.node_args(tail.hir_id);
    (ordinary(tcx, method)
        && args.len() == 1
        && args.type_at(0) == ck.expr_ty(value)
        && tcx.trait_of_assoc(method)?.is_local())
    .then_some(method)
}

fn resolved<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Option<DefId> {
    if !ordinary(tcx, def) || !tcx.trait_of_assoc(def)?.is_local() {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let inst = ty::Instance::try_resolve(tcx, env, def, args).ok()??;
    let ty::InstanceKind::Item(id) = inst.def else { return None };
    (ordinary(tcx, id) && tcx.impl_of_assoc(id).is_some()).then_some(id)
}

fn site(tcx: TyCtxt<'_>, s: Span) -> Option<String> {
    if s.from_expansion() {
        let m = s.ctxt().outer_expn_data().macro_def_id?;
        if !m.is_local() || tcx.visibility(m).is_public() || !matches!(tcx.def_kind(m), DefKind::Macro(..)) {
            return None;
        }
    }
    let span = s.with_ctxt(SyntaxContext::root());
    Some(format!("{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi())))
}

pub fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let qual = |d| tcx.def_path(d).to_string_no_crate_verbose();
    // Every selected item is local. The test target has its own crate
    // disambiguator, so compare its full local path including impl indices.
    let key = |d| tcx.def_path(d).to_string_no_crate_verbose();
    match e.kind {
        ExprKind::MethodCall(seg, value, [], _) => {
            if e.span.from_expansion()
                && matches!(value.kind, ExprKind::Path(_))
                && let Some(at) = site(tcx, e.span)
            {
                println!("expanded_receiver\t{at}");
            }
            let ty::Ref(_, slice, hir::Mutability::Mut) = *ck.expr_ty(value).kind() else { return None };
            if !matches!(slice.kind(), ty::Slice(_))
                || !reborrow(ck, value)
                || !seg.args().is_empty()
                || !matches!(value.kind,ExprKind::Path(hir::QPath::Resolved(None,p)) if p.segments.len()==1 && matches!(p.res,Res::Local(_)))
            {
                return None;
            }
            let source = ck.type_dependent_def_id(e.hir_id)?;
            let args = ck.node_args(e.hir_id);
            if args.len() != 2 || args[1].as_region().is_none() || args.type_at(0) != slice {
                return None;
            }
            let imp = resolved(tcx, owner, source, args)?;
            let target = forwarding(tcx, imp)?;
            let inner = resolved(tcx, owner, target, tcx.mk_args(&[ck.expr_ty(value).into()]))?;
            println!(
                "slice_reborrow\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                site(tcx, e.span)?,
                key(owner.to_def_id()),
                slice,
                qual(source),
                key(imp),
                qual(target),
                key(inner),
                seg.ident.name
            );
        }
        ExprKind::Call(f, [value]) if matches!(value.kind, ExprKind::AddrOf(_, hir::Mutability::Mut, _)) => {
            let ty::Ref(_, slice, hir::Mutability::Mut) = *ck.expr_ty(value).kind() else { return None };
            if !matches!(slice.kind(), ty::Slice(_)) {
                return None;
            }
            let ty::FnDef(target, args) = *ck.expr_ty(f).kind() else { return None };
            let args = args.no_bound_vars()?;
            if args.len() != 1 || args[0].as_type()? != ck.expr_ty(value) {
                return None;
            }
            let inner = resolved(tcx, owner, target, args)?;
            println!(
                "explicit_reborrow\t{}\t{}\t{}\t{}\t{}",
                site(tcx, e.span)?,
                key(owner.to_def_id()),
                slice,
                qual(target),
                key(inner)
            );
        }
        _ => return None,
    }
    Some(())
}
