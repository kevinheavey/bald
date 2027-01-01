//! Compiler evidence for calls that borrow a byte slice or string.
use super::{TyCtxt, TypeckResults, hir, ty};

pub(super) fn whole_text<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    source: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ty::Adt(string, _) = *ck.expr_ty(source).kind() else { return None };
    let method = ck.type_dependent_def_id(e.hir_id)?;
    if string.did().krate != tcx.get_diagnostic_item(rustc_span::sym::Vec)?.krate
        || tcx.def_path(string.did()).to_string_no_crate_verbose() != "::string::String"
        || !tcx.inherent_impls(string.did()).contains(&tcx.inherent_impl_of_assoc(method)?)
        || tcx.item_name(method).as_str() != "as_mut_str"
        || !matches!(*ck.expr_ty(e).kind(), ty::Ref(_, ty, hir::Mutability::Mut) if ty.is_str())
    {
        return None;
    }
    Some(())
}

// A ?Sized parameter may be instantiated by a slice reference instead
// of a bare slice if the body can only observe AsRef<[u8]>. In particular
// do not change size_of_val, type_name, pointer observations, escapes,
// custom trait bounds or uses of a different AsRef implementation.
fn byte_expression<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    local: hir::HirId,
    param: ty::Ty<'tcx>,
) -> Option<bool> {
    use hir::ExprKind;
    if e.span.from_expansion() {
        return None;
    }
    let visit = |child| byte_expression(tcx, ck, child, local, param);
    Some(match e.kind {
        ExprKind::Block(block, None) if block.stmts.is_empty() => visit(block.expr?)?,
        ExprKind::Lit(_) => false,
        ExprKind::Binary(_, left, right) if ck.type_dependent_def_id(e.hir_id).is_none() => {
            visit(left)? | visit(right)?
        }
        ExprKind::MethodCall(segment, receiver, [], _) if segment.args.is_none() => {
            let method = ck.type_dependent_def_id(e.hir_id)?;
            let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
            if let ExprKind::Path(hir::QPath::Resolved(None, path)) = receiver.kind
                && path.res == super::Res::Local(local)
            {
                let args = ck.node_args(e.hir_id);
                if !tcx.is_diagnostic_item(rustc_span::sym::AsRef, tcx.trait_of_assoc(method)?)
                    || tcx.item_name(method).as_str() != "as_ref"
                    || args.type_at(0) != param
                    || args.type_at(1) != bytes
                    || !matches!(*ck.expr_ty(e).kind(),ty::Ref(_, t, hir::Mutability::Not) if t == bytes)
                {
                    return None;
                }
                true
            } else {
                // Inherent methods consume the already projected slice.
                if method.krate != tcx.get_diagnostic_item(rustc_span::sym::AsRef)?.krate
                    || tcx.inherent_impl_of_assoc(method).is_none()
                    || !matches!(*ck.expr_ty(receiver).kind(),ty::Ref(_, t, hir::Mutability::Not) if t == bytes)
                {
                    return None;
                }
                visit(receiver)?
            }
        }
        _ => return None,
    })
}

fn local_bytes<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    f: &'tcx hir::Expr<'tcx>,
    source: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    use hir::ExprKind;
    let ty::FnDef(d, generics) = *ck.expr_ty(f).kind() else { return None };
    let owner = d.as_local()?;
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    let one_slice = generics.skip_binder().types().eq([bytes]);
    if !one_slice
        || f.span.from_expansion()
        || source.span.from_expansion()
        || !matches!(*ck.expr_ty(source).kind(), ty::Ref(_, t, hir::Mutability::Not) if t == bytes)
        || ck.expr_ty_adjusted(source) != ck.expr_ty(source)
        || !matches!(tcx.def_kind(d), super::DefKind::Fn)
            && !(matches!(tcx.def_kind(d), super::DefKind::AssocFn) && tcx.inherent_impl_of_assoc(d).is_some())
    {
        return None;
    }
    let segment = match f.kind {
        ExprKind::Path(hir::QPath::Resolved(_, p)) => p.segments.last()?,
        ExprKind::Path(hir::QPath::TypeRelative(_, s)) => s,
        _ => return None,
    };
    if !matches!(segment.args().args, [hir::GenericArg::Type(t)] if matches!(t.kind, hir::TyKind::Slice(_))) {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner);
    let [arg] = body.params else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = arg.pat.kind else { return None };
    let checked = tcx.typeck(owner);
    let ty::Ref(_, param, hir::Mutability::Not) = *checked.pat_ty(arg.pat).kind() else { return None };
    if !matches!(param.kind(), ty::Param(_)) || !checked.expr_ty(body.value).is_primitive_ty() {
        return None;
    }
    for bound in tcx.param_env(owner).caller_bounds() {
        let tr = bound.as_trait_clause()?.skip_binder().trait_ref;
        if Some(tr.def_id) == tcx.lang_items().meta_sized_trait() && tr.self_ty() == param {
            continue;
        }
        if !tcx.is_diagnostic_item(rustc_span::sym::AsRef, tr.def_id)
            || tr.self_ty() != param
            || tr.args.type_at(1) != bytes
        {
            return None;
        }
    }
    byte_expression(tcx, checked, body.value, local, param)?.then_some(())
}

// Trait::method(slice, ...) infers unsized Self even though the impl
// itself is concrete. Qualify only the trait named at the call site.
// The consumer checks the defining crate against the byte provider.
// No part of the argument list changes solely because Self is a slice.
pub(super) fn explicit_self<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    f: &'tcx hir::Expr<'tcx>,
) -> Option<hir::def_id::DefId> {
    let hir::ExprKind::Path(hir::QPath::Resolved(None, p)) = f.kind else { return None };
    let ty::FnDef(d, args) = *ck.expr_ty(f).kind() else { return None };
    if d.is_local() || !matches!(tcx.def_kind(d), super::DefKind::AssocFn) {
        return None;
    }
    let tr = tcx.trait_of_assoc(d)?;
    let segment = p.segments.iter().rev().nth(1)?;
    let receiver = args.skip_binder().types().next()?;
    (receiver == ty::Ty::new_slice(tcx, tcx.types.u8) && segment.res == super::Res::Def(super::DefKind::Trait, tr))
        .then_some(d)
}

pub(super) fn classify<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<&'static str> {
    use hir::{BorrowKind, ExprKind, Mutability::Not};
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    let (id, receiver, target, range) = match e.kind {
        ExprKind::Call(f, [source]) => {
            if local_bytes(tcx, ck, f, source).is_some() {
                return Some("byte_input");
            }
            // Keep the reference to the active payload. No conversion
            // through String or a platform-specific encoding.
            let ty::FnDef(d, args) = *ck.expr_ty(f).kind() else { return None };
            let ExprKind::AddrOf(BorrowKind::Ref, Not, base) = source.kind else { return None };
            let ty::Adt(cow, types) = *ck.expr_ty(base).kind() else { return None };
            let ty::Ref(_, to, Not) = *ck.expr_ty_adjusted(source).kind() else { return None };
            let ty::Adt(os, _) = *to.kind() else { return None };
            return (!d.is_local()
                && matches!(tcx.def_kind(d), super::DefKind::AssocFn)
                && tcx.trait_of_assoc(d).is_some()
                && args.skip_binder().types().next()? == bytes
                && tcx.is_diagnostic_item(rustc_span::sym::Cow, cow.did())
                && types.types().next()? == to
                && tcx.get_diagnostic_name(os.did()).is_some_and(|n| n.as_str() == "OsStr"))
            .then_some("os_bytes");
        }
        ExprKind::Call(f, [receiver, index]) if let ty::FnDef(d, args) = *ck.expr_ty(f).kind() => {
            (d, receiver, args.skip_binder().types().next()?, index)
        }
        ExprKind::MethodCall(_, receiver, [index], _) => {
            (ck.type_dependent_def_id(e.hir_id)?, receiver, ck.node_args(e.hir_id).types().next()?, index)
        }
        _ => return None,
    };
    // Standard range indexing of actual bytes is distinct from indexing
    // the nominal wrapper. Do not project user-defined RangeBounds.
    let ty::Ref(_, original, borrow) = *ck.expr_ty(receiver).kind() else { return None };
    if target != original || !(target == bytes || matches!(*target.kind(),ty::Array(t,_) if t==tcx.types.u8)) {
        return None;
    }
    let ty::Ref(_, result, access) = *ck.expr_ty(e).kind() else { return None };
    let ty::Adt(index, _) = *ck.expr_ty(range).kind() else { return None };
    if result != bytes
        || id.krate != tcx.get_diagnostic_item(rustc_span::sym::AsRef)?.krate
        || index.did().krate != id.krate
        || !matches!(
            tcx.def_path(index.did()).to_string_no_crate_verbose().as_str(),
            "::ops::range::Range"
                | "::ops::range::RangeFrom"
                | "::ops::range::RangeTo"
                | "::ops::range::RangeFull"
                | "::ops::range::RangeInclusive"
                | "::ops::range::RangeToInclusive"
        )
    {
        return None;
    }
    match tcx.def_path(id).to_string_no_crate_verbose().as_str() {
        "::ops::index::Index::index" if !access.is_mut() => Some("byte_subslice"),
        "::ops::index::IndexMut::index_mut" if access.is_mut() && borrow.is_mut() => Some("byte_subslice_mut"),
        _ => None,
    }
}

// Only a literal array with no elements can be replaced this way.
// An empty subslice can still have the address of a real allocation.
// Keep sized uses (including method receivers) and const code intact.
pub(super) fn empty_literal<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    as_bytes: bool,
) -> Option<&'static str> {
    use hir::ExprKind;
    use rustc_middle::ty::consts::ConstExt;

    if e.span.from_expansion() {
        return None;
    }
    let (array, call) = match e.kind {
        ExprKind::MethodCall(m, array, [], _) if m.ident.name.as_str() == "as_slice" && m.args.is_none() => {
            (array, true)
        }
        ExprKind::Lit(_) | ExprKind::AddrOf(..) => (e, false),
        _ => return None,
    };
    if array.span.from_expansion() {
        return None;
    }
    let role = match array.kind {
        ExprKind::Lit(lit) if matches!(&lit.node, rustc_ast::LitKind::ByteStr(b, _) if b.as_byte_str().is_empty()) => {
            "byte_literal"
        }
        ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, a)
            if matches!(a.kind, ExprKind::Array([])) && !a.span.from_expansion() =>
        {
            "array_literal"
        }
        _ => return None,
    };
    if !as_bytes
        || tcx.hir_body_const_context(e.hir_id.owner.def_id).is_some()
        || !matches!(*ck.expr_ty(array).kind(), ty::Ref(_, t, hir::Mutability::Not)
            if matches!(*t.kind(), ty::Array(u, len) if u == tcx.types.u8 && len.try_to_target_usize(tcx) == Some(0)))
    {
        return Some("-");
    }
    if call {
        let method = ck.type_dependent_def_id(e.hir_id)?;
        if method.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
            || tcx.item_name(method).as_str() != "as_slice"
            || !tcx.inherent_impl_of_assoc(method).is_some_and(|imp| {
                matches!(*tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(), ty::Array(..))
            })
            || ck.expr_ty(e) != ck.expr_ty_adjusted(e)
        {
            return Some("-");
        }
        return Some(if role == "byte_literal" { "byte_literal_slice" } else { "array_literal_slice" });
    }
    Some(role)
}

// Follow format_args!'s tuple of borrowed arguments. Resolve both the
// formatter constructor and the selected conversion on a real &[u8].
// An identical-looking method on another type is only a veto.
pub(super) fn text_result<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, Option<hir::def_id::DefId>)> {
    use hir::{ExprKind, Mutability::Not, QPath};
    use rustc_span::sym;
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ty::FnDef(constructor, _) = *ck.expr_ty(f).kind() else { return None };
    if !e.span.from_expansion()
        || tcx.def_kind(constructor) != super::DefKind::AssocFn
        || tcx.item_name(constructor).as_str() != "new_debug"
    {
        return None;
    }
    let imp = tcx.inherent_impl_of_assoc(constructor)?;
    let ty::Adt(runtime, _) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return None };
    if tcx.lang_items().format_argument()? != runtime.did() {
        return None;
    }
    let ExprKind::Field(args, index) = arg.kind else { return None };
    let ExprKind::Path(QPath::Resolved(None, path)) = args.kind else { return None };
    let super::Res::Local(binding) = path.res else { return None };
    let hir::Node::LetStmt(init) = tcx.parent_hir_node(binding) else { return None };
    let ExprKind::Tup(fields) = init.init?.kind else { return None };
    let reference = fields.get(index.name.as_str().parse::<usize>().ok()?)?;
    let ExprKind::AddrOf(hir::BorrowKind::Ref, Not, value) = reference.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [], _) = value.kind else { return None };
    if value.span.from_expansion()
        || !reference.span.from_expansion()
        || reference.span != arg.span
        || reference.span.lo() != value.span.lo()
        || reference.span.hi() != value.span.hi()
        || ck.expr_ty(arg) != ck.expr_ty(reference)
    {
        return None;
    }
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    let text = || {
        let method = ck.type_dependent_def_id(value.hir_id)?;
        let ty::Adt(d, types) = *ck.expr_ty(value).kind() else { return None };
        (tcx.is_diagnostic_item(sym::Result, d.did())
            && matches!(*types.type_at(0).kind(), ty::Ref(_, t, Not) if t.is_str())
            && ck.expr_ty(value) == ck.expr_ty_adjusted(value)
            && matches!(*ck.expr_ty(receiver).kind(), ty::Ref(_, t, Not) if t == bytes)
            && ck.expr_ty(receiver) == ck.expr_ty_adjusted(receiver)
            && tcx.trait_of_assoc(method).is_some()
            && ck.node_args(value.hir_id).types().next() == Some(bytes))
        .then_some(method)
    };
    Some((value, text()))
}
