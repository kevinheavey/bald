//! Some external APIs expose both a borrowed entry point and a by-value
//! entry point. For an unsized slice, prove from the dependency MIR that
//! both paths pass the same shared or mutable borrow to the same trait method.
use super::*;
use hir::def_id::DefId;
use rustc_attr_ir::{InlineAttr, OptimizeAttr};
use rustc_middle::mir::{self, Operand, Rvalue, StatementKind as S, TerminatorKind as K, UnwindAction};

type Call<'tcx> = (DefId, ty::GenericArgsRef<'tcx>);

fn ordinary(tcx: TyCtxt<'_>, id: DefId) -> bool {
    tcx.def_kind(id) == DefKind::AssocFn
        && tcx.associated_item(id).is_method()
        && !ty::InstanceKind::Item(id).requires_caller_location(tcx)
        && !tcx.is_const_fn(id)
        && tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder().safety().is_safe()
}

// Require the complete runtime body. Accept just one temporary for
// either a builtin reborrow or a move, a call returning into _0 and
// return. An unwind edge may only propagate the original exception.
fn forward<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, arity: usize, reborrow: Option<hir::Mutability>) -> Option<Call<'tcx>> {
    if id.is_local() || !ordinary(tcx, id) || !tcx.is_mir_available(id) {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(id);
    if !attrs.flags.is_empty()
        || !attrs.target_features.is_empty()
        || !matches!(attrs.inline, InlineAttr::None | InlineAttr::Hint | InlineAttr::Always)
        || !matches!(attrs.optimize, OptimizeAttr::Default)
        || attrs.instrument_fn.is_some()
        || attrs.instruction_set.is_some()
        || attrs.linkage.is_some()
        || attrs.link_section.is_some()
        || attrs.symbol_name.is_some()
    {
        return None;
    }
    let body = tcx.optimized_mir(id);
    if body.arg_count != arity
        || body.local_decls.len() != arity + 2
        || body.source_scopes.iter().any(|s| s.inlined.is_some())
    {
        return None;
    }
    let arg = mir::Local::from_usize(arity);
    let temp = mir::Local::from_usize(arity + 1);
    let blocks = &body.basic_blocks;
    let first = &blocks[mir::START_BLOCK];
    let [live, assign] = first.statements.as_slice() else { return None };
    let S::Assign(pair) = &assign.kind else { return None };
    if !matches!(live.kind,S::StorageLive(l) if l==temp) || pair.0.as_local() != Some(temp) {
        return None;
    }
    match (&pair.1, reborrow) {
        // No instructions run between reserving the unique reference
        // and the one argument call that activates it.
        (
            Rvalue::Ref(
                _,
                mir::BorrowKind::Mut { kind: mir::MutBorrowKind::Default | mir::MutBorrowKind::TwoPhaseBorrow },
                place,
            ),
            Some(hir::Mutability::Mut),
        )
        | (Rvalue::Ref(_, mir::BorrowKind::Shared, place), Some(hir::Mutability::Not))
            if place.local == arg && matches!(place.projection[..], [mir::ProjectionElem::Deref]) =>
        {
            ()
        }
        (Rvalue::Use(Operand::Move(place), _), None) if place.as_local() == Some(arg) => (),
        _ => return None,
    }
    let K::Call { func, args, destination, target: Some(ret), unwind, .. } = &first.terminator().kind else {
        return None;
    };
    let [value] = args.as_ref() else { return None };
    if !matches!(value.node,Operand::Move(p) if p.as_local()==Some(temp))
        || destination.as_local() != Some(mir::RETURN_PLACE)
        || ret.as_usize() != 1
    {
        return None;
    }
    let last = &blocks[*ret];
    if !matches!(last.terminator().kind, K::Return)
        || !matches!(last.statements.as_slice(),[s] if matches!(s.kind,S::StorageDead(l) if l==temp))
    {
        return None;
    }
    match unwind {
        UnwindAction::Continue if blocks.len() == 2 => (),
        UnwindAction::Cleanup(b)
            if blocks.len() == 3
                && b.as_usize() == 2
                && blocks[*b].is_cleanup
                && blocks[*b].statements.is_empty()
                && matches!(blocks[*b].terminator().kind, K::UnwindResume) =>
        {
            ()
        }
        _ => return None,
    }
    let (method, args) = func.const_fn_def()?;
    (tcx.trait_of_assoc(method).is_some() && ordinary(tcx, method)).then_some((method, args))
}

fn instantiate<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: ty::TypingEnv<'tcx>,
    (def, params): Call<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<Call<'tcx>> {
    let raw = ty::EarlyBinder::bind(tcx, params).instantiate(tcx, args);
    Some((def, tcx.try_normalize_erasing_regions(env, raw).ok()?))
}

struct Route<'tcx> {
    other: DefId,
    args: ty::GenericArgsRef<'tcx>,
    through: DefId,
    terminal: DefId,
}

impl Route<'_> {
    fn key(&self, tcx: TyCtxt<'_>, old: DefId) -> String {
        [old, self.through, self.terminal, self.other].map(|i| format!("{:?}", tcx.def_path_hash(i))).join("/")
    }
}

fn route<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, (old, args): Call<'tcx>) -> Option<Route<'tcx>> {
    if old.is_local()
        || tcx.def_kind(old) != DefKind::AssocFn
        || !args.types().any(|t| matches!(t.kind(), ty::Slice(_)))
    {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(old)? else {
        return None;
    };
    if tcx.generics_of(imp).count() != 0 || !tcx.visibility(old).is_public() {
        return None;
    }
    let sig = tcx.fn_sig(old).instantiate_identity().skip_norm_wip().skip_binder();
    let [receiver, borrowed] = sig.inputs() else {
        return None;
    };
    let ty::Ref(_, object, hir::Mutability::Not) = receiver.kind() else {
        return None;
    };
    let ty::Ref(_, t, mutability) = borrowed.kind() else {
        return None;
    };
    let ty::Param(param) = t.kind() else {
        return None;
    };
    let actual = args.type_at(param.index as usize);
    if !matches!(actual.kind(), ty::Slice(_)) {
        return None;
    }
    let reference = match mutability {
        hir::Mutability::Mut => ty::Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, actual),
        hir::Mutability::Not => ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, actual),
    };
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let (method, sub) = instantiate(tcx, env, forward(tcx, old, 2, Some(*mutability))?, args)?;
    let first = ty::Instance::try_resolve(tcx, env, method, sub).ok()??;
    let ty::InstanceKind::Item(through) = first.def else {
        return None;
    };
    let (last, params) = instantiate(tcx, env, forward(tcx, through, 1, Some(*mutability))?, first.args)?;
    let single = tcx.mk_args(&[reference.into()]);
    if params != single
        || !matches!(ty::Instance::try_resolve(tcx, env, last, params).ok()??.def, ty::InstanceKind::Item(_))
    {
        return None;
    }
    // Select the unique peer whose sole generic argument is taken by
    // value and passed untouched to the identical trait method.
    let mut peers = tcx.associated_items(imp).in_definition_order().filter_map(|item| {
        let id = item.def_id;
        if id == old || !item.is_method() || !tcx.visibility(id).is_public() || tcx.generics_of(id).count() != 1 {
            return None;
        }
        let peer = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
        let [r, value] = peer.inputs() else {
            return None;
        };
        if !matches!(r.kind(),ty::Ref(_,ty,hir::Mutability::Not) if ty == object)
            || !matches!(value.kind(),ty::Param(p) if p.index==0)
        {
            return None;
        }
        let (target, substitutions) = forward(tcx, id, 2, None)?;
        if target != last || substitutions != tcx.mk_args(&[(*value).into()]) {
            return None;
        }
        Some(id)
    });
    let other = peers.next()?;
    peers.next().is_none().then_some(Route { other, args: single, through, terminal: last })
}

pub fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::MethodCall(segment, recv, [arg], _) = e.kind else {
        return None;
    };
    if !segment.args().is_empty()
        || [e.span, segment.ident.span, recv.span, arg.span].iter().any(|s| s.from_expansion())
        || !matches!(ck.expr_ty(arg).kind(),ty::Ref(_,t,_) if matches!(t.kind(),ty::Slice(_)))
    {
        return None;
    }
    box_slice::binding(ck, recv)?;
    // Taking a shared reference by value would copy the reference
    // directly. Require the original built-in reborrow and spell it out
    // at the new call, keeping the same place and evaluation order.
    let form = if matches!(ck.expr_ty(arg).kind(), ty::Ref(_, _, hir::Mutability::Not)) {
        use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability, DerefAdjustKind};
        box_slice::binding(ck, arg)?;
        if !matches!(ck.expr_adjustments(arg), [d,b]
            if matches!(d.kind,Adjust::Deref(DerefAdjustKind::Builtin))
            && matches!(b.kind,Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Not)))
            && ck.expr_ty_adjusted(arg)==ck.expr_ty(arg))
        {
            return None;
        }
        "shared"
    } else {
        if !slice_receiver::reborrow(ck, arg) {
            return None;
        }
        match arg.kind {
            ExprKind::Field(base, _) => {
                box_slice::binding(ck, base)?;
                if !ck.expr_adjustments(base).is_empty()
                    || !matches!(ck.expr_ty(base).kind(),ty::Adt(def,_) if def.is_struct() && !def.repr().packed())
                {
                    return None;
                }
                "field"
            }
            // The reference is already explicit. Keep the index expression
            // and its side effects exactly where the caller wrote them.
            ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, place)
                if let ExprKind::Index(base, index, _) = place.kind
                    && !place.span.from_expansion()
                    && !base.span.from_expansion()
                    && index.span.is_desugaring(rustc_span::hygiene::DesugaringKind::RangeExpr)
                    && !index.span.ctxt().outer_expn_data().call_site.from_expansion()
                    && matches!(ck.expr_ty(place).kind(), ty::Slice(_))
                    && matches!(ck.expr_ty(base).peel_refs().kind(), ty::Array(..) | ty::Slice(_))
                    && tcx.trait_of_assoc(ck.type_dependent_def_id(place.hir_id)?)
                        == tcx.lang_items().index_mut_trait()
                    && box_slice::binding(ck, base).is_some() =>
            {
                "range"
            }
            _ => return None,
        }
    };
    let def = ck.type_dependent_def_id(e.hir_id)?;
    let path = route(tcx, owner, (def, ck.node_args(e.hir_id)))?;
    if path.args.type_at(0) != ck.expr_ty(arg) {
        return None;
    }
    println!(
        "slice_forward\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{form}",
        location(tcx, e.span),
        location(tcx, segment.ident.span),
        location(tcx, arg.span),
        location(tcx, arg.span.shrink_to_hi()),
        segment.ident.name,
        tcx.item_name(path.other),
        path.key(tcx, def),
        tcx.def_path_str(path.terminal)
    );
    Some(())
}

pub fn canonicalize<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, body: &mut mir::Body<'tcx>) {
    projection::compare_calls(tcx, body, |call, span| {
        let path = route(tcx, owner, call)?;
        println!("slice_route\t{}\t{}", location(tcx, span), path.key(tcx, call.0));
        Some((path.other, path.args))
    });
}
