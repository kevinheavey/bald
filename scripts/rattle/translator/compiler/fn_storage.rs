//! A function item is a ZST until Rust reifies it. For a cast to an
//! opaque data pointer, find the concrete, in-scope function pointer type.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, hir, location, ty};
use rustc_span::Span;
use ty::adjustment::{Adjust, PointerCoercion};

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) {
    if let ExprKind::Call(f, _) = e.kind {
        // The final image needs Rattle's C adapter even when the
        // pointer came from a different crate or a local function.
        let ty = ck.expr_ty_adjusted(f);
        if matches!(ty.kind(), ty::FnPtr(..))
            && ty.fn_sig(tcx).skip_binder().abi() == (rustc_abi::ExternAbi::C { unwind: false })
        {
            let caller = tcx.def_path(e.hir_id.owner.to_def_id()).to_string_no_crate_verbose();
            let signature = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(ty.to_string()));
            println!("indirect_c_call\t{caller}\t{signature}");
        }
        return;
    }
    let ExprKind::Cast(value, to) = e.kind else { return };
    if c_address(tcx, ck, e) {
        return;
    }
    let original = ck.expr_ty(value);
    let result = ck.expr_ty(e);
    let ty::RawPtr(pointee, mutability) = result.kind() else { return };
    if !matches!(original.kind(), ty::FnDef(..) | ty::FnPtr(..)) {
        return;
    }
    // An atomic function slot may use a private unit struct as a tag.
    // Never reinterpret pointers to records with fields or generic tags.
    let tag = match pointee.kind() {
        _ if pointee.is_unit() => None,
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_struct()
                && adt.did().is_local()
                && adt.all_fields().next().is_none()
                && !tcx.visibility(adt.did()).is_public()
                && !adt.has_dtor(tcx) =>
        {
            Some(adt.did())
        }
        _ => return,
    };
    let owner = tcx.def_path_str(e.hir_id.owner.to_def_id());
    let reject = |why: &str| println!("fn_storage_refuse\t{owner}\t{why}");
    let pointer = ck.expr_ty_adjusted(value);
    let ty::FnPtr(..) = pointer.kind() else { return reject("missing resolved function pointer") };
    let sig = pointer.fn_sig(tcx).skip_binder();
    if !matches!(sig.abi(), rustc_abi::ExternAbi::Rust | rustc_abi::ExternAbi::C { unwind: false })
        || sig.c_variadic()
        || !matches!(value.kind, ExprKind::Path(_))
    {
        return reject("function pointer needs a direct Rust or non-unwinding C path");
    }
    let kind = match (original.kind(), ck.expr_adjustments(value)) {
        (ty::FnDef(id, _), [a])
            if matches!(a.kind, Adjust::Pointer(PointerCoercion::ReifyFnPointer(_)))
                && !ty::InstanceKind::Item(*id).requires_caller_location(tcx) =>
        {
            "item"
        }
        (ty::FnPtr(..), []) => "pointer",
        _ => return reject("unexpected function pointer adjustment"),
    };
    let (scope, raw) = match (tag, &to.kind) {
        (None, hir::TyKind::Path(path))
            if let Res::Def(DefKind::TyAlias, id) = ck.qpath_res(path, to.hir_id)
                && id.is_local()
                && tcx.generics_of(id).count() == 0 =>
        {
            (tcx.parent(id), tcx.item_name(id).to_string())
        }
        (Some(id), hir::TyKind::Ptr(p))
            if !e.span.from_expansion()
                && let hir::TyKind::Path(ref path) = p.ty.kind
                && let Res::Def(DefKind::Struct, d) = ck.qpath_res(path, p.ty.hir_id)
                && d == id =>
        {
            let qualifier = if mutability.is_mut() { "mut" } else { "const" };
            (tcx.parent(id), format!("*{qualifier} {}", tcx.item_name(id)))
        }
        _ => return reject("opaque pointer needs a local named alias"),
    };
    let mut aliases = tcx.hir_free_items().map(|i| i.owner_id.to_def_id()).filter(|&id| {
        tcx.def_kind(id) == DefKind::TyAlias
            && tcx.parent(id) == scope
            && tcx.generics_of(id).count() == 0
            && tcx.type_of(id).instantiate_identity().skip_norm_wip() == pointer
    });
    let (Some(alias), None) = (aliases.next(), aliases.next()) else {
        return reject("missing or ambiguous matching function type");
    };
    let span = e.span;
    let source = if span.from_expansion() {
        let Some(m) = span.ctxt().outer_expn_data().macro_def_id.and_then(|id| id.as_local()) else {
            return reject("external macro");
        };
        if tcx.effective_visibilities(()).is_exported(m)
            || tcx.def_span(m).from_expansion()
            || value.span.ctxt() != span.ctxt()
            || to.span.ctxt() != span.ctxt()
            || tcx.def_ident_span(alias).is_none_or(|s| s.ctxt() != span.ctxt())
        {
            return reject("opaque or exported macro");
        }
        "macro"
    } else {
        "direct"
    };
    let span = Span::with_root_ctxt(span.lo(), span.hi());
    // Test-only dependencies can change rustc's preferred public path to
    // the same type. Compare the defining paths in the whole signature.
    let pointer = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(pointer.to_string()));
    let result = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(result.to_string()));
    println!(
        "fn_storage\t{}\t{}\t{source}\t{kind}\t{}\t{}\t{owner}\t{pointer}\t{result}",
        location(tcx, span),
        location(tcx, span.shrink_to_hi()),
        tcx.item_name(alias),
        raw
    );
}

// The dialect's ptr::fn_addr excludes the C ABI. For an already reified
// C pointer, control the conversion through a raw pointer on x86-64 Linux.
// Item coercions and Rust ABI addresses have separate checks.
fn c_address<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> bool {
    let ExprKind::Cast(value, target) = e.kind else { return false };
    let original = ck.expr_ty(value);
    let ty::FnPtr(..) = original.kind() else { return false };
    let sig = original.fn_sig(tcx).skip_binder();
    if sig.abi() != (rustc_abi::ExternAbi::C { unwind: false }) {
        return false;
    }
    let result = ck.expr_ty(e);
    let word = result == tcx.types.usize;
    let raw = match (*result.kind(), &target.kind) {
        (ty::RawPtr(pointee, hir::Mutability::Not), hir::TyKind::Ptr(_))
            if pointee.is_unit()
                || tcx.erase_and_anonymize_regions(pointee) == tcx.erase_and_anonymize_regions(original) =>
        {
            result
        }
        _ if word => ty::Ty::new_imm_ptr(tcx, tcx.types.unit),
        _ => return false,
    };
    let owner = tcx.def_path_str(e.hir_id.owner.to_def_id());
    if sig.c_variadic()
        || !ck.expr_adjustments(value).is_empty()
        || e.span.from_expansion()
        || value.span.from_expansion()
        || target.span.from_expansion()
        || !matches!(value.kind,ExprKind::Path(ref q) if matches!(ck.qpath_res(q,value.hir_id),Res::Local(_)))
    {
        println!("c_address_refuse\t{owner}\texpected a direct, fixed C function pointer binding");
        return true;
    }
    let chained = matches!(tcx.parent_hir_node(e.hir_id),hir::Node::Expr(p) if
        matches!(p.kind,ExprKind::Cast(..)|ExprKind::Binary(..)));
    let unsafe_block=tcx.hir_parent_iter(e.hir_id)
        .take_while(|(id,_)|id.owner==e.hir_id.owner)
        .any(|(_,node)|matches!(node,hir::Node::Block(b) if matches!(b.rules,hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided))));
    // Qualified MIR identifies anonymous implementations by definition
    // hash. Keep that identity in addition to the readable owner name.
    let id = e.hir_id.owner.to_def_id();
    let mut key = owner.clone();
    let mut parent = id;
    while let Some(p) = tcx.opt_parent(parent) {
        parent = p;
        if matches!(tcx.def_kind(p), DefKind::Impl { .. }) {
            let path = tcx.def_path(id).to_string_no_crate_verbose();
            let prefix = tcx.def_path(p).to_string_no_crate_verbose();
            if let Some(suffix) = path.strip_prefix(&prefix) {
                key = format!("{:?}>{suffix}", tcx.def_path_hash(p));
            }
            break;
        }
    }
    let show = |t: ty::Ty<'tcx>| ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(t.to_string()));
    println!(
        "c_address\t{}\t{}\t{owner}\t{}\t{}\t{word}\t{unsafe_block}\t{chained}\t{key}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        show(original),
        show(raw)
    );
    true
}
