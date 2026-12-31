//! Follow a direct, concrete raw descriptor through one generic function.
//! It must reach the standard conversion exactly once with no other type
//! observations. Check the original identity and generated field projection.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{self, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind};

fn descriptor_bound(tcx: TyCtxt<'_>, id: DefId) -> Option<DefId> {
    let std = tcx.get_diagnostic_item(rustc_span::sym::HashMap)?.krate;
    let identity = ty::GenericArgs::identity_for_item(tcx, id);
    let mut found = None;
    for (clause, _) in tcx.explicit_clauses_of(id).instantiate_own(tcx, identity) {
        let bound = clause.skip_norm_wip().as_trait_clause()?.no_bound_vars()?;
        let tr = bound.trait_ref;
        if bound.polarity != ty::ClausePolarity::Positive
            || !matches!(tr.self_ty().kind(), ty::Param(p) if p.index == 0)
        {
            return None;
        }
        if Some(tr.def_id) == tcx.lang_items().sized_trait() {
            continue;
        }
        if tr.def_id.krate != std
            || tcx.def_path(tr.def_id).to_string_no_crate_verbose() != "::os::fd::raw::IntoRawFd"
            || found.replace(tr.def_id).is_some()
        {
            return None;
        }
    }
    found
}

fn projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    method: DefId,
    args: ty::GenericArgsRef<'tcx>,
    wrapped: bool,
) -> Option<DefId> {
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let inst = ty::Instance::try_resolve(tcx, env, method, args).ok()??;
    let ty::InstanceKind::Item(id) = inst.def else { return None };
    if id.is_local() != wrapped
        || !wrapped && id.krate != method.krate
        || !tcx.is_mir_available(id)
        || inst.def.requires_caller_location(tcx)
        || !tcx.promoted_mir(id).is_empty()
    {
        return None;
    }
    let body = tcx.optimized_mir(id);
    if body.arg_count != 1
        || body.local_decls.len() != 2
        || body.basic_blocks.len() != 1
        || body.return_ty() != tcx.types.i32
        || body.local_decls[mir::Local::from_usize(1)].ty != args.type_at(0)
    {
        return None;
    }
    let bb = &body.basic_blocks[mir::START_BLOCK];
    let [s] = bb.statements.as_slice() else { return None };
    let StatementKind::Assign(pair) = &s.kind else { return None };
    if pair.0.as_local()? != mir::RETURN_PLACE || !matches!(bb.terminator().kind, TerminatorKind::Return) {
        return None;
    }
    let Rvalue::Use(Operand::Copy(place), _) = &pair.1 else { return None };
    if place.local.as_usize() != 1 {
        return None;
    }
    match (&place.projection[..], wrapped) {
        ([], false) => Some(id),
        ([ProjectionElem::Field(field, t)], true) if field.as_usize() == 0 && *t == tcx.types.i32 => Some(id),
        _ => None,
    }
}

fn direct(tcx: TyCtxt<'_>, id: DefId, tr: DefId) -> Option<DefId> {
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    if !matches!(sig.inputs(), [t] if matches!(t.kind(), ty::Param(p) if p.index == 0))
        || !sig.safety().is_safe()
        || sig.abi() != rustc_abi::ExternAbi::Rust
        || !tcx.is_mir_available(id)
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
    {
        return None;
    }
    let method = ref_flow::consumed_by(tcx, id)?;
    (tcx.assoc_parent(method) == Some((tr, DefKind::Trait)) && tcx.item_name(method).as_str() == "into_raw_fd")
        .then_some(method)
}

fn identity(tcx: TyCtxt<'_>, id: DefId) -> String {
    // Rustc uses different crate IDs for the local test harness.
    if id.is_local() { format!("local{}", tcx.def_path(id).to_string_no_crate_verbose()) } else { forward::id(tcx, id) }
}

// No additional borrow, temporary, destructor or overloaded operation
// may be introduced when the inferred argument becomes an explicit i32.
fn leaf<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, value: &hir::Expr<'tcx>) -> Option<String> {
    if value.span.from_expansion() {
        return None;
    }
    match value.kind {
        ExprKind::Path(hir::QPath::Resolved(None, path)) => match path.res {
            Res::Local(_) => Some("local\t-\t-".to_owned()),
            Res::Def(DefKind::Const, id) if tcx.generics_of(id).count() == 0 => {
                // A declaration rebuilt as Rust metadata can have a new crate ID.
                // Also compare its resolved path and actual signed i32 value.
                let env = ty::TypingEnv::fully_monomorphized();
                let bits = tcx.const_eval_poly(id).ok()?.try_to_bits_for_ty(tcx, env, tcx.types.i32)?;
                let number = u32::try_from(bits).ok()?.cast_signed();
                let path = tcx.def_path(id).to_string_no_crate_verbose();
                Some(format!("{}\t{}{path}\t{number}", identity(tcx, id), tcx.crate_name(id.krate)))
            }
            _ => None,
        },
        ExprKind::Lit(lit) => Some(format!("{:?}\t-\t-", lit.node)),
        ExprKind::Unary(hir::UnOp::Neg, expr)
            if !expr.span.from_expansion()
                && ck.type_dependent_def_id(value.hir_id).is_none()
                && let ExprKind::Lit(lit) = expr.kind =>
        {
            Some(format!("-{:?}\t-\t-", lit.node))
        }
        _ => None,
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ty::FnDef(id, types) = *ck.expr_ty(f).kind() else { return None };
    if tcx.def_kind(id) != DefKind::Fn {
        return None;
    }
    let types = types.no_bound_vars()?;
    if types.len() != 1 {
        return None;
    }
    let t = types[0].as_type()?;
    let (wrapped, value) = if t == tcx.types.i32 {
        (false, arg)
    } else if let ty::Adt(def, args) = *t.kind()
        && def.did().is_local()
        && tcx.item_name(def.did()).as_str() == "__BaldRawFd"
        && tcx.parent(def.did()).is_crate_root()
        && def.is_struct()
        && args.is_empty()
        && def.non_enum_variant().fields.len() == 1
        && def.repr().transparent()
        && !def.has_dtor(tcx)
        && let ExprKind::Call(ctor, [value]) = arg.kind
        && let ty::FnDef(constructor, _) = *ck.expr_ty(ctor).kind()
        && Some(constructor) == def.non_enum_variant().ctor_def_id()
        && ck.expr_ty(value) == tcx.types.i32
        && ck.expr_adjustments(value).is_empty()
    {
        (true, value)
    } else {
        return None;
    };
    let tr = descriptor_bound(tcx, id)?;
    let site = location(tcx, arg.span);
    let target = identity(tcx, id);
    if let ExprKind::Path(hir::QPath::Resolved(None, path)) = f.kind
        && matches!(path.res, Res::Def(DefKind::Fn, key) if key==id)
        && path.segments.iter().all(|s| s.args.is_none())
        && ck.expr_adjustments(f).is_empty()
        && ck.expr_adjustments(arg).is_empty()
        && ck.expr_ty(arg) == t
        && !e.span.from_expansion()
        && !f.span.from_expansion()
        && !arg.span.from_expansion()
        && let Some(source) = leaf(tcx, ck, value)
        && let Some(method) = direct(tcx, id, tr)
        && let Some(implementation) = projection(tcx, owner, method, types, wrapped)
    {
        println!(
            "raw_fd\t{}\t{site}\t{}\t{target}\t{source}\t{}\t{}",
            if wrapped { "wrapped" } else { "direct" },
            location(tcx, arg.span.shrink_to_hi()),
            forward::id(tcx, method),
            forward::id(tcx, implementation)
        );
    } else {
        println!("raw_fd_unknown\t{site}\t{target}");
    }
    Some(())
}
