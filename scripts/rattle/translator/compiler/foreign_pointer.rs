//! A single load of a process-owned C pointer. The caller compares all
//! remaining typed MIR, plus the exact destination and symbol. The
//! generated native object's load and relocation are checked separately.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, location, projection, ty};
use hir::{
    Mutability::Not,
    def_id::{DefId, LocalDefId},
};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags as Flags,
    mir::{
        self, BasicBlock, Body, Local, MentionedItem, Operand, Rvalue, StatementKind, TerminatorKind, UnwindAction,
        interpret::Scalar,
    },
};

fn byte<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<&'static str> {
    let ty::RawPtr(p, Not) = *t.kind() else { return None };
    if p == tcx.types.i8 {
        Some("i8")
    } else if p == tcx.types.u8 {
        Some("u8")
    } else {
        None
    }
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, expr: &'tcx hir::Expr<'tcx>, check: &'tcx TypeckResults<'tcx>) {
    if let ExprKind::Path(ref path) = expr.kind
        && let Res::Def(DefKind::Static { mutability: Not, nested: false, .. }, id) = check.qpath_res(path, expr.hir_id)
        && id.is_local()
        && tcx.is_foreign_item(id)
        && tcx.def_kind(tcx.parent(tcx.parent(id))) == DefKind::Fn
        && let Some(decl) = tcx.def_ident_span(id)
        && let Some(kind) = byte(tcx, check.expr_ty(expr))
    {
        println!(
            "pointer_read\t{}\t{}\t{}\t{}",
            location(tcx, decl),
            location(tcx, expr.span),
            tcx.item_name(id),
            kind
        );
    }
}

// Changing the path expression to a call adds precisely this HIR id.
// Later sibling closures can refer to later ids in the same owner.
pub(super) fn added_call(tcx: TyCtxt<'_>, owner: LocalDefId, getter: &str) -> Option<hir::HirId> {
    let ExprKind::Block(block, _) = tcx.hir_body_owned_by(owner).value.kind else { return None };
    let hir::StmtKind::Let(local) = block.stmts.get(1)?.kind else { return None };
    let ExprKind::Block(inner, _) = local.init?.kind else { return None };
    let expr = inner.expr?;
    let ExprKind::Call(callee, []) = expr.kind else { return None };
    let ExprKind::Path(ref path) = callee.kind else { return None };
    let Res::Def(DefKind::Fn, def) = tcx.typeck(owner).qpath_res(path, callee.hir_id) else { return None };
    (inner.stmts.is_empty() && binding(tcx, def, owner, getter)).then_some(expr.hir_id)
}

fn binding(tcx: TyCtxt<'_>, id: DefId, owner: LocalDefId, expected: &str) -> bool {
    if !id.is_local()
        || !tcx.is_foreign_item(id)
        || tcx.parent(tcx.parent(id)) != owner.to_def_id()
        || tcx.item_name(id).as_str() != expected
    {
        return false;
    }
    let a = tcx.codegen_fn_attrs(id);
    a.flags == (Flags::NO_MANGLE | Flags::FOREIGN_ITEM)
        && a.symbol_name.is_none()
        && a.link_ordinal.is_none()
        && a.linkage.is_none()
        && a.import_linkage.is_none()
        && a.foreign_item_symbol_aliases.is_empty()
        && a.target_features.is_empty()
        && tcx.symbol_name(ty::Instance::mono(tcx, id)).name == expected
}

// Require the read to be the first operation of the function. There
// must be no other use of the address of the C slot.
fn read<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, body: &mut Body<'tcx>, expected: &str) -> Option<Local> {
    let first = &mut body.basic_blocks.as_mut_preserves_cfg()[mir::START_BLOCK];
    let [address, copy, ..] = first.statements.as_slice() else { return None };
    let StatementKind::Assign(a) = &address.kind else { return None };
    let (slot, Rvalue::Use(Operand::Constant(source), ..)) = &**a else { return None };
    let temp = slot.as_local()?;
    let id = source.check_static_ptr(tcx)?;
    let Scalar::Ptr(pointer, _) = source.const_.try_to_scalar()? else { return None };
    let StatementKind::Assign(b) = &copy.kind else { return None };
    let (dest, Rvalue::Use(Operand::Copy(place), ..)) = &**b else { return None };
    let local = dest.as_local()?;
    let ty = body.local_decls[local].ty;
    if !matches!(tcx.def_kind(id), DefKind::Static { mutability: Not, nested: false, .. })
        || !binding(tcx, id, owner, expected)
        || pointer.prov_and_relative_offset().1.bytes() != 0
        || tcx.type_of(id).instantiate_identity().skip_norm_wip() != ty
        || !matches!(body.local_decls[temp].ty.kind(),ty::RawPtr(t,Not) if *t==ty)
        || place.local != temp
        || !matches!(&place.projection[..], [mir::ProjectionElem::Deref])
    {
        return None;
    }
    first.statements.drain(..2);
    projection::remove_temporary(tcx, body, temp)?;
    (local < temp).then_some(local)
}

// A non-unwinding zero-argument call introduces a new entry block.
// Only merge its successor if it has no other predecessors.
fn call<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, body: &mut Body<'tcx>, expected: &str) -> Option<Local> {
    let first = &body.basic_blocks[mir::START_BLOCK];
    let term = first.terminator();
    let TerminatorKind::Call { func, args, destination, target: Some(next), unwind: UnwindAction::Unreachable, .. } =
        &term.kind
    else {
        return None;
    };
    let (id, subst) = func.const_fn_def()?;
    let local = destination.as_local()?;
    if !first.statements.is_empty()
        || first.is_cleanup
        || !args.is_empty()
        || !subst.is_empty()
        || next.as_usize() != 1
        || body.basic_blocks[*next].is_cleanup
        || !binding(tcx, id, owner, expected)
    {
        return None;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
    if !sig.inputs().is_empty()
        || sig.c_variadic()
        || sig.safety().is_safe()
        || sig.abi() != (rustc_abi::ExternAbi::C { unwind: false })
        || body.local_decls[local].ty != sig.output()
    {
        return None;
    }
    let Operand::Constant(c) = func else { return None };
    let mentions = body.mentioned_items.as_mut()?;
    let item = MentionedItem::Fn(c.ty());
    if mentions.first()?.node != item
        || mentions[0].span != term.source_info.span
        || mentions.iter().skip(1).any(|m| m.node == item)
    {
        return None;
    }
    mentions.remove(0);
    let blocks = body.basic_blocks.as_mut();
    blocks.raw.remove(0);
    for bb in blocks {
        let term = bb.terminator_mut();
        if term.successors().any(|b| b.as_usize() <= 1) {
            return None;
        }
        term.successors_mut(|b| *b = BasicBlock::from_usize(b.as_usize() - 1));
    }
    Some(local)
}

pub(super) fn canonicalize<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    body: &Body<'tcx>,
    spec: &str,
) -> Option<Body<'tcx>> {
    let (step, symbol) = spec.split_once(':')?;
    if body.coroutine.is_some() || body.source_scopes.iter().any(|s| s.inlined.is_some()) {
        return None;
    }
    let mut copy = body.clone();
    let dest = match step {
        "read" => read(tcx, owner, &mut copy, symbol)?,
        "call" => {
            added_call(tcx, owner, symbol)?;
            call(tcx, owner, &mut copy, symbol)?
        }
        _ => return None,
    };
    let kind = byte(tcx, copy.local_decls[dest].ty)?;
    if dest.as_usize() != body.arg_count + 1 {
        return None;
    }
    println!(
        "pointer_input\t{step}\t{symbol}\t{}\t{kind}\t{}",
        tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose(),
        dest.as_usize()
    );
    Some(copy)
}
