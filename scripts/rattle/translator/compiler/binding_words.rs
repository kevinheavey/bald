//! Expose a variadic operand's ABI representation. Keep the actual
//! pointer and its mutability, and never treat a niche as a spare bit.
//! Each generated conversion is resolved again in the edited caller.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, hir, ty};
use hir::def_id::CrateNum;
use rustc_span::sym;

fn promoted(t: ty::Ty<'_>) -> bool {
    matches!(
        t.kind(),
        ty::Int(ty::IntTy::I32 | ty::IntTy::I64 | ty::IntTy::Isize)
            | ty::Uint(ty::UintTy::U32 | ty::UintTy::U64 | ty::UintTy::Usize)
    )
}

fn local(tcx: TyCtxt<'_>, ck: &TypeckResults<'_>, e: &hir::Expr<'_>) -> bool {
    let ExprKind::Path(ref path) = e.kind else { return false };
    matches!(ck.qpath_res(path,e.hir_id),Res::Local(id)
        if tcx.hir_enclosing_body_owner(id)==tcx.hir_enclosing_body_owner(e.hir_id))
        && !e.span.from_expansion()
        && ck.expr_adjustments(e).is_empty()
}

pub(super) struct Word<'tcx> {
    pub(super) op: &'static str,
    pub(super) exposed: ty::Ty<'tcx>,
    pub(super) origin: String,
}

// The C provider has no dependency on this record's crate. Preserve
// the borrow in the caller, then cast its address to a thin void
// pointer. The original type and every layout component travel with
// the caller's evidence. No new dependency is introduced in the API.
fn record_address<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    supplier: CrateNum,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<Word<'tcx>> {
    let ExprKind::AddrOf(hir::BorrowKind::Ref, access, value) = arg.kind else { return None };
    let ty::Ref(_, t, m) = *ck.expr_ty(arg).kind() else { return None };
    if m != access || !local(tcx, ck, value) || ck.expr_ty(value) != t {
        return None;
    }
    let ty::Adt(def, args) = *t.kind() else { return None };
    let id = def.did();
    let env = ty::TypingEnv::fully_monomorphized();
    if id.is_local()
        || id.krate == supplier
        || !args.is_empty()
        || !def.is_struct()
        || !tcx.visibility(id).is_public()
        || !def.repr().c()
        || def.repr().pack.is_some()
        || def.repr().align.is_some()
        || def.repr().simd()
        || t.needs_drop(tcx, env)
        || !tcx.type_is_copy_modulo_regions(env, t)
        || def.non_enum_variant().is_field_list_non_exhaustive()
    {
        return None;
    }
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    let mut offset = 0;
    let mut fields = Vec::new();
    for (index, field) in def.non_enum_variant().fields.iter().enumerate() {
        let element = field.ty(tcx, args).skip_norm_wip();
        if !field.vis.is_public()
            || !super::bindings::integer(element)
            || layout.fields.offset(index).bytes() != offset
            || field.name.as_str().starts_with(|c: char| c.is_ascii_digit())
        {
            return None;
        }
        let field_layout = tcx.layout_of(env.as_query_input(element)).ok()?;
        fields.push(format!("{}:{}:{offset}", field.name, element));
        offset = offset.checked_add(field_layout.size.bytes())?;
    }
    if fields.is_empty() || layout.size.bytes() != offset {
        return None;
    }
    let module = super::bindings::modules(tcx, id)?;
    let name = tcx.item_name(id);
    let root = tcx.crate_name(id.krate);
    let path = if module.is_empty() { format!("{root}::{name}") } else { format!("{root}::{module}::{name}") };
    let origin = format!("{path}|{offset}|{}|{}", layout.align.abi.bytes(), fields.join(","));
    let void = tcx.type_of(tcx.lang_items().c_void()?).instantiate_identity().skip_norm_wip();
    Some(Word { op: "record address", exposed: ty::Ty::new_ptr(tcx, void, m), origin })
}

// Re-resolve the exact source operand under the casts. Checking only
// the outer pointer would miss a change of referent or mutability.
fn observed_record<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    supplier: CrateNum,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<Word<'tcx>> {
    let ExprKind::Block(block, None) = arg.kind else { return None };
    let end = block.expr?;
    let ExprKind::Cast(raw, _) = end.kind else { return None };
    let ExprKind::Cast(value, _) = raw.kind else { return None };
    use ty::adjustment::{Adjust, AutoBorrow, DerefAdjustKind};
    let word = record_address(tcx, ck, supplier, value)?;
    let ty::Ref(_, inner, m) = *ck.expr_ty(value).kind() else { return None };
    // A reference cast to its own pointee type reborrows as raw. Do
    // not accept overloaded deref, an unsizing, or weakened access.
    let [deref, borrow] = ck.expr_adjustments(value) else { return None };
    (!value.span.from_expansion()
        && matches!(deref.kind, Adjust::Deref(DerefAdjustKind::Builtin))
        && deref.target == inner
        && matches!(borrow.kind,Adjust::Borrow(AutoBorrow::RawPtr(access)) if access==m)
        && borrow.target == ck.expr_ty(raw)
        && ck.expr_ty(raw) == ty::Ty::new_ptr(tcx, inner, m)
        && ck.expr_ty(end) == word.exposed
        && ck.expr_ty(arg) == word.exposed
        && [raw, end, arg].iter().all(|e| !e.span.from_expansion() && ck.expr_adjustments(e).is_empty()))
    .then_some(word)
}

pub(super) fn operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    supplier: CrateNum,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<Word<'tcx>> {
    if arg.span.from_expansion() || !ck.expr_adjustments(arg).is_empty() {
        return None;
    }
    let t = ck.expr_ty(arg);
    let (mut base, ptr) = match *t.kind() {
        ty::Ref(..) => return record_address(tcx, ck, supplier, arg),
        ty::RawPtr(inner, m) => (inner, Some(m)),
        ty::Adt(..) => (t, None),
        _ => return None,
    };
    if !local(tcx, ck, arg) {
        // Also allow a raw pointer formed at the call from a single
        // local. The additional cast neither re-evaluates nor loads it.
        let ExprKind::Cast(value, _) = arg.kind else { return None };
        let ExprKind::AddrOf(hir::BorrowKind::Ref, m, place) = value.kind else { return None };
        // The existing cast has already formed the raw pointer even
        // when its local is captured by a closure. Keep the complete
        // borrow and cast intact, changing only the raw pointee type.
        let ExprKind::Path(ref path) = place.kind else { return None };
        if Some(m) != ptr
            || ck.expr_ty(place) != base
            || !matches!(ck.qpath_res(path, place.hir_id), Res::Local(_))
            || !ck.expr_adjustments(place).is_empty()
            || place.span.from_expansion()
            || value.span.from_expansion()
        {
            return None;
        }
    }
    let ty::Adt(def, args) = *base.kind() else { return None };
    let env = ty::TypingEnv::fully_monomorphized();
    let origin = tcx.def_path_str(def.did());
    if ptr.is_none()
        && tcx.is_diagnostic_item(sym::NonZero, def.did())
        && def.did().krate == tcx.lang_items().sized_trait()?.krate
    {
        let exposed = args.type_at(0);
        if !promoted(exposed) || !def.repr().transparent() {
            return None;
        }
        let a = tcx.layout_of(env.as_query_input(base)).ok()?;
        let b = tcx.layout_of(env.as_query_input(exposed)).ok()?;
        // get() removes the nonzero validity restriction.
        if a.size != b.size || a.align != b.align {
            return None;
        }
        return Some(Word { op: "get", exposed, origin });
    }

    // Every layer must be a local, concrete, transparent, single
    // field wrapper. A same-sized repr(C) type is insufficient.
    if !def.did().is_local() {
        return None;
    }
    while let ty::Adt(def, args) = *base.kind()
        && def.did().is_local()
    {
        if !def.is_struct()
            || !args.is_empty()
            || !def.repr().transparent()
            || def.repr().align.is_some()
            || def.repr().packed()
            || base.needs_drop(tcx, env)
            || !tcx.type_is_copy_modulo_regions(env, base)
        {
            return None;
        }
        let [field] = def.non_enum_variant().fields.raw.as_slice() else { return None };
        let inner = tcx.try_normalize_erasing_regions(env, field.ty(tcx, args)).ok()?;
        let outer = tcx.layout_of(env.as_query_input(base)).ok()?;
        let payload = tcx.layout_of(env.as_query_input(inner)).ok()?;
        if outer.size.bytes() == 0
            || outer.size != payload.size
            || outer.align != payload.align
            || outer.backend_repr != payload.backend_repr
            || outer.fields.offset(0).bytes() != 0
        {
            return None;
        }
        base = inner;
    }
    match ptr {
        None if promoted(base) => Some(Word { op: "bits", exposed: base, origin }),
        Some(m) if matches!(base.kind(),ty::Adt(def,args) if def.did().krate==supplier && args.is_empty()) => {
            Some(Word { op: "pointer", exposed: ty::Ty::new_ptr(tcx, base, m), origin })
        }
        _ => None,
    }
}

pub(super) fn observed<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    supplier: CrateNum,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<Word<'tcx>> {
    let (op, value) = match arg.kind {
        ExprKind::Block(..) => return observed_record(tcx, ck, supplier, arg),
        ExprKind::Cast(value, _) => ("pointer", value),
        ExprKind::Call(f, [value]) => {
            let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
            if tcx.is_intrinsic(id, sym::transmute) {
                ("bits", value)
            } else if tcx.def_kind(id) == DefKind::AssocFn
                && id.krate == tcx.lang_items().sized_trait()?.krate
                && tcx.item_name(id).as_str() == "get"
                && let Some(imp) = tcx.impl_of_assoc(id)
                && !tcx.impl_is_of_trait(imp)
                && let ty::Adt(def, _) = tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind()
                && tcx.is_diagnostic_item(sym::NonZero, def.did())
            {
                ("get", value)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let item = operand(tcx, ck, supplier, value)?;
    (op == item.op && ck.expr_ty(arg) == item.exposed && ck.expr_adjustments(arg).is_empty()).then_some(item)
}
