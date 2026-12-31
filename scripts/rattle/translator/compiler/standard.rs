//! Observe standard calls that need a different spelling in the Rust dialect.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, ty};
use rustc_span::{SyntaxContext, sym};

fn numeric<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::MethodCall(seg, receiver, [_], _) = e.kind else { return None };
    if seg.ident.name != sym::fmt || e.span.from_expansion() {
        return None;
    }
    let target = ck.type_dependent_def_id(e.hir_id)?;
    let tr = tcx.trait_of_assoc(target)?;
    let core = tcx.get_diagnostic_item(sym::From)?.krate;
    if tr.krate != core
        || !matches!(tcx.def_path(tr).to_string_no_crate_verbose().as_str(), "::fmt::LowerExp" | "::fmt::UpperExp")
    {
        return None;
    }
    let (state, field) = if let ExprKind::MethodCall(get, field, [], _) = receiver.kind
        && get.ident.name.as_str() == "get"
        && ck.type_dependent_def_id(receiver.hir_id)?.krate == core
    {
        ("get", field)
    } else {
        ("original", receiver)
    };
    if !matches!(field.kind, ExprKind::Field(..)) {
        return None;
    }
    let ty::Adt(def, args) = *ck.expr_ty(field).kind() else { return None };
    if def.did().krate != core || tcx.def_path(def.did()).to_string_no_crate_verbose() != "::num::nonzero::NonZero" {
        return None;
    }
    let number = args.type_at(0);
    if !number.is_integral() || (state == "get" && ck.expr_ty(receiver) != number) {
        return None;
    }
    println!(
        "standard_exp\t{state}\t{}\t{}\t{}\t{number}\t{:?}",
        location(tcx, receiver.span),
        location(tcx, receiver.span.shrink_to_hi()),
        tcx.item_name(tr),
        tcx.def_path_hash(target)
    );
    Some(())
}

fn os_string<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::MethodCall(_, receiver, _, _) = e.kind else { return None };
    if receiver.span.from_expansion() {
        return None;
    }
    let (state, base) = match receiver.kind {
        ExprKind::Call(f, [arg]) => {
            let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
            if tcx.def_kind(id) != DefKind::AssocFn {
                return None;
            }
            if !tcx.is_diagnostic_item(sym::AsRef, tcx.trait_of_assoc(id)?) {
                return None;
            }
            let input = if let ExprKind::AddrOf(_, hir::Mutability::Not, x) = arg.kind { x } else { arg };
            ("borrow", input)
        }
        _ => {
            let deref = if let ExprKind::AddrOf(_, hir::Mutability::Not, x) = receiver.kind { x } else { receiver };
            let ExprKind::Unary(hir::UnOp::Deref, inner) = deref.kind else { return None };
            let trait_id = tcx.trait_of_assoc(ck.type_dependent_def_id(deref.hir_id)?)?;
            if tcx.lang_items().deref_trait() != Some(trait_id) {
                return None;
            }
            let base = if let ExprKind::Unary(hir::UnOp::Deref, x) = inner.kind { x } else { inner };
            ("original", base)
        }
    };
    if super::box_slice::binding(ck, base).is_none() {
        return None;
    }
    let source = ck.expr_ty(base);
    let ty::Adt(cow, args) = *source.peel_refs().kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Cow, cow.did()) {
        return None;
    }
    let item = args.type_at(1);
    let ty::Adt(os, _) = *item.kind() else { return None };
    if ck.expr_ty(receiver).peel_refs() != item
        || os.did().krate != tcx.get_diagnostic_item(sym::HashMap)?.krate
        || tcx.def_path(os.did()).to_string_no_crate_verbose() != "::ffi::os_str::OsStr"
    {
        return None;
    }
    let target = ck.type_dependent_def_id(e.hir_id)?;
    let mode = match source.kind() {
        ty::Ref(_, _, hir::Mutability::Not) => "reference",
        ty::Adt(..) => "owned",
        _ => return None,
    };
    let ty =
        ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(ck.expr_ty_adjusted(receiver).to_string()));
    println!(
        "standard_os\t{state}\t{}\t{}\t{mode}\t{ty}\t{:?}",
        location(tcx, receiver.span),
        location(tcx, receiver.span.shrink_to_hi()),
        tcx.def_path_hash(target)
    );
    Some(())
}

fn bytes<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    if !f.span.from_expansion() || !matches!(arg.kind, ExprKind::Lit(_)) {
        return None;
    }
    let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
    if !matches!(tcx.def_kind(id), DefKind::AssocFn | DefKind::Fn) {
        return None;
    }
    let method = tcx.item_name(id);
    let state = match method.as_str() {
        "bytes"
            if id.krate == tcx.get_diagnostic_item(sym::From)?.krate
                && tcx.type_of(tcx.impl_of_assoc(id)?).instantiate_identity().skip_norm_wip().is_str() =>
        {
            "original"
        }
        "__rt_str_bytes" if id.is_local() && tcx.parent(id) == hir::def_id::LOCAL_CRATE.as_def_id() => "alias",
        _ => return None,
    };
    let defined = f.span.ctxt().outer_expn_data().macro_def_id?;
    if !defined.is_local() || !matches!(tcx.def_kind(defined), DefKind::Macro(..)) {
        return None;
    }
    let at = f.span.with_ctxt(SyntaxContext::root());
    let text = tcx.sess.source_map().span_to_snippet(at).ok()?;
    if !matches!(text.as_str(), "::core::primitive::str::bytes" | "$crate::__rt_str_bytes") {
        return None;
    }
    println!(
        "standard_bytes\t{state}\t{}\t{}\t{}\t{:?}",
        location(tcx, at),
        location(tcx, at.shrink_to_hi()),
        tcx.item_name(defined),
        tcx.def_path_hash(defined)
    );
    Some(())
}

// Match only the str -> &Path conversion at an ordinary local binding
// or as the uncoerced function item passed to Result::map. Reject a
// similarly named method on a custom type, even if it returns &Path.
fn path_view<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<()> {
    let standard = tcx.get_diagnostic_item(sym::HashMap)?.krate;
    let is_path = |id: hir::def_id::DefId| {
        id.krate == standard && tcx.get_diagnostic_name(id).is_some_and(|s| s.as_str() == "Path")
    };
    let text = |ty: ty::Ty<'tcx>| matches!(*ty.kind(),ty::Ref(_,base,hir::Mutability::Not) if base.is_str());
    let original = |id, args: ty::GenericArgsRef<'tcx>| {
        if tcx.def_kind(id) != DefKind::AssocFn
            || !tcx.is_diagnostic_item(sym::AsRef, tcx.trait_of_assoc(id)?)
            || !args.first()?.as_type()?.is_str()
        {
            return None;
        }
        let path = args.get(1)?.as_type()?.ty_adt_def()?.did();
        is_path(path).then_some(("original", path))
    };
    let converted = |f: &hir::Expr<'_>| {
        let ty::FnDef(id, args) = *ck.expr_ty(f).kind() else { return None };
        let args = args.no_bound_vars()?;
        if let Some(found) = original(id, args) {
            return Some(found);
        }
        if tcx.def_kind(id) != DefKind::AssocFn
            || tcx.item_name(id) != sym::new
            || tcx.trait_of_assoc(id).is_some()
            || !args.first()?.as_type()?.is_str()
        {
            return None;
        }
        let owner = tcx.impl_of_assoc(id)?;
        let path = tcx.type_of(owner).instantiate_identity().skip_norm_wip().ty_adt_def()?.did();
        (is_path(path) && tcx.inherent_impls(path).contains(&owner)).then_some(("constructor", path))
    };
    if e.span.from_expansion() {
        return None;
    }
    let (span, mode, binding, (state, path)) = match e.kind {
        ExprKind::MethodCall(_, _, [f], _) => {
            let method = ck.type_dependent_def_id(e.hir_id)?;
            if tcx.item_name(method).as_str() != "map" {
                return None;
            }
            let adt =
                tcx.type_of(tcx.inherent_impl_of_assoc(method)?).instantiate_identity().skip_norm_wip().ty_adt_def()?;
            if !tcx.is_diagnostic_item(sym::Result, adt.did())
                || tcx.trait_of_assoc(method).is_some()
                || f.span.from_expansion()
                || !matches!(f.kind, ExprKind::Path(_))
                || !ck.expr_adjustments(f).is_empty()
            {
                return None;
            }
            (f.span, "map", None, converted(f)?)
        }
        ExprKind::MethodCall(_, receiver, [], _) if text(ck.expr_ty(receiver)) => {
            (e.span, "local", Some(receiver), original(ck.type_dependent_def_id(e.hir_id)?, ck.node_args(e.hir_id))?)
        }
        ExprKind::Call(f, [arg]) if text(ck.expr_ty(arg)) => {
            let result = converted(f)?;
            if result.0 != "constructor" {
                return None;
            }
            (e.span, "local", Some(arg), result)
        }
        _ => return None,
    };
    if let Some(local) = binding {
        if local.span.from_expansion() || super::box_slice::binding(ck, local).is_none() {
            return None;
        }
        let ty::Ref(_, to, hir::Mutability::Not) = *ck.expr_ty(e).kind() else { return None };
        if to.ty_adt_def()?.did() != path {
            return None;
        }
    }
    println!(
        "path_view\t{state}\t{}\t{}\t{mode}\t{:?}",
        location(tcx, span),
        location(tcx, span.shrink_to_hi()),
        tcx.def_path_hash(path)
    );
    Some(())
}

// Resolve the real standard function before looking at the source spelling.
// A custom AsRef<Path> can run user code. The target AsPath trait has a
// different contract, so admit only the standard borrowed and owned forms.
fn rename_arg<'tcx>(tcx: TyCtxt<'tcx>, mut ty: ty::Ty<'tcx>) -> Option<String> {
    let mut refs = String::new();
    while let ty::Ref(_, inner, hir::Mutability::Not) = *ty.kind() {
        refs.push('&');
        ty = inner;
    }
    let kind = match *ty.kind() {
        ty::Str => "str",
        ty::Adt(adt, args) if args.is_empty() => {
            let def = adt.did();
            let path = tcx.def_path(def).to_string_no_crate_verbose();
            if def.krate == tcx.get_diagnostic_item(sym::HashMap)?.krate {
                match path.as_str() {
                    "::path::Path" => "Path",
                    "::path::PathBuf" => "PathBuf",
                    "::ffi::os_str::OsStr" => "OsStr",
                    "::ffi::os_str::OsString" => "OsString",
                    _ => return None,
                }
            } else if def.krate == tcx.get_diagnostic_item(sym::Vec)?.krate && path == "::string::String" {
                "String"
            } else {
                return None;
            }
        }
        _ => return None,
    };
    Some(refs + kind)
}

fn rename<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &hir::Expr<'tcx>,
    path: &hir::QPath<'tcx>,
) -> Option<()> {
    let target = ck.qpath_res(path, e.hir_id).opt_def_id()?;
    if target.is_local()
        || tcx.def_kind(target) != DefKind::Fn
        || tcx.item_name(target).as_str() != "rename"
        || target.krate != tcx.get_diagnostic_item(sym::HashMap)?.krate
        || tcx.def_path(target).to_string_no_crate_verbose() != "::fs::rename"
    {
        return None;
    }
    let site = location(tcx, e.span);
    if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
        && let ExprKind::Call(f, [_, _]) = parent.kind
        && f.hir_id == e.hir_id
        && !e.span.from_expansion()
        && !parent.span.from_expansion()
        && ck.expr_adjustments(e).is_empty()
        && let ty::FnDef(item, args) = *ck.expr_ty(e).kind()
        && item == target
        && let Some(args) = args.no_bound_vars()
        && args.len() == 2
        && let Some(from) = rename_arg(tcx, args.type_at(0))
        && let Some(to) = rename_arg(tcx, args.type_at(1))
    {
        println!("rename_site\t{site}\t{}\t{from}\t{to}", location(tcx, e.span.shrink_to_hi()));
    } else {
        println!("rename_block\t{site}");
    }
    Some(())
}

// Identify the actual core function or inherent raw-pointer method. A trait
// method with the same name, or a store of a different width, is unrelated.
fn byte_store<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let (target, span) = match e.kind {
        ExprKind::Path(ref q) => (ck.qpath_res(q, e.hir_id).opt_def_id()?, e.span),
        ExprKind::MethodCall(seg, ..) if seg.ident.name.as_str() == "write_volatile" => {
            (ck.type_dependent_def_id(e.hir_id)?, seg.ident.span)
        }
        _ => return None,
    };
    if target.krate != tcx.lang_items().sized_trait()?.krate
        || !matches!(tcx.def_kind(target), DefKind::Fn | DefKind::AssocFn)
        || tcx.item_name(target).as_str() != "write_volatile"
    {
        return None;
    }
    let is_method = tcx.def_kind(target) == DefKind::AssocFn;
    if is_method {
        let imp = tcx.inherent_impl_of_assoc(target)?;
        if !matches!(
            tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(),
            ty::RawPtr(_, hir::Mutability::Mut)
        ) {
            return None;
        }
    } else if tcx.def_path(target).to_string_no_crate_verbose() != "::ptr::write_volatile" {
        return None;
    }
    let args = ck.node_args(e.hir_id);
    if args.len() != 1 || args.type_at(0) != tcx.types.u8 {
        return None;
    }
    let call = match e.kind {
        ExprKind::MethodCall(_, ptr, [byte], _) if is_method => Some(("method", e, ptr, byte)),
        ExprKind::Path(_) if !is_method => {
            if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                && let ExprKind::Call(f, [ptr, byte]) = parent.kind
                && f.hir_id == e.hir_id
            {
                Some(("function", parent, ptr, byte))
            } else {
                None
            }
        }
        _ => None,
    };
    let start = location(tcx, span);
    if let Some((kind, outer, ptr, byte)) = call
        && !e.span.from_expansion()
        && !outer.span.from_expansion()
        && ck.expr_adjustments(e).is_empty()
        && ck.expr_adjustments(ptr).is_empty()
        && ck.expr_adjustments(byte).is_empty()
        && matches!(*ck.expr_ty(ptr).kind(),ty::RawPtr(t,hir::Mutability::Mut) if t==tcx.types.u8)
        && ck.expr_ty(byte) == tcx.types.u8
    {
        println!("byte_store_site\t{kind}\t{start}\t{}", location(tcx, span.shrink_to_hi()));
    } else {
        println!("byte_store_block\t{start}");
    }
    Some(())
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    match e.kind {
        ExprKind::Path(ref q) => {
            byte_store(tcx, ck, e);
            rename(tcx, ck, e, q);
        }
        ExprKind::Call(..) => {
            path_view(tcx, ck, e);
            bytes(tcx, ck, e);
        }
        ExprKind::MethodCall(..) => {
            byte_store(tcx, ck, e);
            path_view(tcx, ck, e);
            numeric(tcx, ck, e);
            os_string(tcx, ck, e);
        }
        _ => (),
    }
}
