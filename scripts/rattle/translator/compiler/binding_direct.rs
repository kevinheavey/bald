//! A runtime value exported by a binding crate may be a safe function
//! whose entire implementation is one C call. Require both a direct
//! source call (after macro expansion) and the complete typed MIR shape.
//! Keep the wrapper's Rust-facing name and ABI distinct from the symbol.
use super::{
    ExprKind, TyCtxt,
    binding_inline::settings,
    bindings::{Mode, checked_foreign, integer, modules},
    hir, ty,
};
use hir::def_id::{DefId, LocalDefId};
use rustc_attr_ir::OptimizeAttr;
use rustc_middle::mir::{self, Operand, TerminatorKind, UnwindAction};
use std::collections::{BTreeSet, HashSet};

struct Forward {
    target: DefId,
    wrapper: String,
    import: String,
}

// With MIR optimization disabled rustc may materialize each argument
// as a temporary. Accept the exact live, copy, move, dead sequence, or
// the optimized direct copies. Neither form permits any extra work.
fn operands(body: &mir::Body<'_>, ret: mir::BasicBlock) -> bool {
    use mir::{Rvalue, StatementKind as S};
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let TerminatorKind::Call { args, .. } = &entry.terminator().kind else {
        return false;
    };
    let start = &entry.statements;
    let end = &body.basic_blocks[ret].statements;
    let n = body.arg_count;
    if args.len() != n {
        return false;
    }
    if start.is_empty() {
        return end.is_empty()
            && body.local_decls.len() == n + 1
            && args
                .iter()
                .enumerate()
                .all(|(i, x)| matches!(x.node,Operand::Copy(p) if p.as_local().is_some_and(|v|v.as_usize()==i+1)));
    }
    if start.len() != n * 2 || end.len() != n || body.local_decls.len() != n * 2 + 1 {
        return false;
    }
    for (i, arg) in args.iter().enumerate() {
        let S::StorageLive(temp) = start[i * 2].kind else {
            return false;
        };
        let S::Assign(assign) = &start[i * 2 + 1].kind else {
            return false;
        };
        if temp.as_usize() != n + i + 1
            || assign.0.as_local() != Some(temp)
            || !matches!(assign.1,Rvalue::Use(Operand::Copy(p),_) if p.as_local().is_some_and(|v|v.as_usize()==i+1))
            || !matches!(arg.node,Operand::Move(p) if p.as_local()==Some(temp))
            || !matches!(end[n-i-1].kind,S::StorageDead(v) if v==temp)
        {
            return false;
        }
    }
    true
}

// A successful match records all operands, both ABIs, the exact target
// path and symbol, and the only permitted control flow. Compare this
// between crates, since rustc assigns new DefIds to regenerated imports.
fn forward(tcx: TyCtxt<'_>, id: DefId) -> Option<Forward> {
    let (attr, abi) = settings(tcx, id)?;
    if tcx.is_const_fn(id)
        || !tcx.is_mir_available(id)
        || ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || !matches!(tcx.codegen_fn_attrs(id).optimize, OptimizeAttr::Default)
    {
        return None;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().no_bound_vars()?;
    if !sig.safety().is_safe() || !integer(sig.output()) || !sig.inputs().iter().all(|&t| integer(t)) {
        return None;
    }
    let body = tcx.optimized_mir(id);
    let blocks = &body.basic_blocks;
    if body.coroutine.is_some()
        || body.spread_arg.is_some()
        || !tcx.promoted_mir(id).is_empty()
        || body.arg_count != sig.inputs().len()
        || blocks.len() != 2
        || blocks.iter().any(|block| block.is_cleanup)
    {
        return None;
    }
    let TerminatorKind::Call { func, destination, target: Some(ret), unwind: UnwindAction::Unreachable, .. } =
        &blocks[mir::START_BLOCK].terminator().kind
    else {
        return None;
    };
    if ret.as_usize() != 1
        || !matches!(blocks[*ret].terminator().kind, TerminatorKind::Return)
        || destination.as_local() != Some(mir::RETURN_PLACE)
        || !operands(body, *ret)
    {
        return None;
    }
    let (target, generics) = func.const_fn_def()?;
    if target.krate != id.krate
        || !generics.is_empty()
        || checked_foreign(tcx, target, Mode::Demand)?
        || !tcx.visibility(target).is_public()
    {
        return None;
    }
    let callee = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().no_bound_vars()?;
    if callee.c_variadic() || callee.inputs() != sig.inputs() || callee.output() != sig.output() {
        return None;
    }
    let path = modules(tcx, id)?;
    let name = tcx.item_name(id);
    let module = modules(tcx, target)?;
    let symbol = tcx.item_name(target);
    let inputs = sig.inputs().iter().map(ToString::to_string).collect::<Vec<_>>().join(",");
    let out = sig.output();
    Some(Forward {
        target,
        wrapper: format!("{path}\t{name}\t{attr}\t{abi}\t{inputs}\t{out}\t{module}\t{symbol}"),
        import: format!("function\t{module}\t{symbol}\t{inputs}\t{out}"),
    })
}

pub(super) fn supply(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<String> {
    settings(tcx, id.to_def_id())?;
    if tcx.is_const_fn(id.to_def_id()) {
        return None;
    }
    let body = tcx.hir_body_owned_by(id);
    let ExprKind::Block(block, None) = body.value.kind else {
        return None;
    };
    if !block.stmts.is_empty() || !matches!(block.rules, hir::BlockCheckMode::DefaultBlock) {
        return None;
    }
    let ExprKind::Block(tail, None) = block.expr?.kind else {
        return None;
    };
    if !tail.stmts.is_empty()
        || !matches!(tail.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided))
    {
        return None;
    }
    let ExprKind::Call(callee, args) = tail.expr?.kind else {
        return None;
    };
    let ExprKind::Path(path) = &callee.kind else {
        return None;
    };
    let ck = tcx.typeck(id);
    if args.len() != body.params.len() || !ck.expr_adjustments(callee).is_empty() {
        return None;
    }
    for (param, arg) in body.params.iter().zip(args) {
        let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = param.pat.kind else {
            return None;
        };
        let ExprKind::Path(p) = &arg.kind else {
            return None;
        };
        if !ck.expr_adjustments(arg).is_empty()
            || !matches!(ck.qpath_res(p,arg.hir_id),hir::def::Res::Local(v) if v==binding)
        {
            return None;
        }
    }
    let resolved = ck.qpath_res(path, callee.hir_id).opt_def_id()?;
    let info = forward(tcx, id.to_def_id())?;
    (resolved == info.target).then(|| format!("direct-body\t{}", info.wrapper))
}

pub(super) fn demand(
    tcx: TyCtxt<'_>,
    id: DefId,
    names: &HashSet<DefId>,
    result: &mut BTreeSet<String>,
) -> Option<String> {
    let info = forward(tcx, id)?;
    if !names.contains(&info.target) {
        return None;
    }
    result.insert(info.import);
    Some(format!("direct-call\t{}", info.wrapper))
}
