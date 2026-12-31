//! Recognize a local, copyable range selector on an actual slice or str.
//! The syntax pass checks the complete bodies and the field projections.
//! Rustc supplies identities, including the called inherent method and From.
use super::*;
use hir::def_id::DefId;

fn is_range<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    matches!(ty.kind(), ty::Adt(adt, args)
        if Some(adt.did()) == tcx.lang_items().range_struct()
        && args.len() == 1 && args.type_at(0) == tcx.types.usize)
}

fn selector<'tcx>(tcx: TyCtxt<'tcx>, arg: ty::Ty<'tcx>) -> Option<DefId> {
    let ty::Adt(adt, args) = arg.kind() else { return None };
    if !adt.did().is_local()
        || !adt.is_struct()
        || !args.is_empty()
        || adt.repr().packed()
        || adt.non_enum_variant().fields.len() != 2
        || adt.non_enum_variant().fields.iter().any(|f| f.ty(tcx, args).skip_norm_wip() != tcx.types.usize)
        || !tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), arg)
    {
        return None;
    }
    Some(adt.did())
}

fn tail(tcx: TyCtxt<'_>, method: DefId) -> Option<&hir::Expr<'_>> {
    let e = tcx.hir_body_owned_by(method.as_local()?).value;
    let ExprKind::Block(block, None) = e.kind else { return None };
    if !block.stmts.is_empty() {
        return None;
    }
    block.expr
}

fn conversion<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, arg: ty::Ty<'tcx>) -> Option<(DefId, &'static str)> {
    let op = tcx.associated_items(def).in_definition_order().find(|m| tcx.def_kind(m.def_id) == DefKind::AssocFn)?;
    let expr = tail(tcx, op.def_id)?;
    let ck = tcx.typeck(op.def_id.as_local()?);
    let ExprKind::AddrOf(_, _, sub) = expr.kind else { return None };
    let ExprKind::Index(_, range, _) = sub.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [], _) = range.kind else { return None };
    let method = ck.type_dependent_def_id(range.hir_id)?;
    let imp = tcx.inherent_impl_of_assoc(method)?;
    let target = ck.expr_ty(range);
    if !method.is_local()
        || ck.expr_ty(receiver) != arg
        || !is_range(tcx, target)
        || ck.expr_ty_adjusted(range) != target
        || tcx.type_of(imp).instantiate_identity().skip_norm_wip() != arg
    {
        return None;
    }
    let body = tail(tcx, method)?;
    let via = if let ExprKind::Call(f, [_]) = body.kind {
        let types = tcx.typeck(method.as_local()?);
        let ty::FnDef(callee, args) = types.expr_ty(f).kind() else { return None };
        let args = args.skip_binder();
        if tcx.def_kind(*callee) != DefKind::AssocFn
            || !tcx.is_diagnostic_item(rustc_span::sym::From, tcx.trait_of_assoc(*callee)?)
            || args.type_at(0) != target
            || args.type_at(1) != arg
        {
            return None;
        }
        "from"
    } else {
        "direct"
    };
    Some((method, via))
}

// Only the compiler's Index and IndexMut on an unsized receiver with a
// local selector use this pass. Vec-like owners keep the accessor pass.
pub fn discover(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    let op = if Some(tr.def_id) == tcx.lang_items().index_trait() {
        "index"
    } else if Some(tr.def_id) == tcx.lang_items().index_mut_trait() {
        "index_mut"
    } else {
        if tcx.is_diagnostic_item(rustc_span::sym::From, tr.def_id)
            && is_range(tcx, tr.self_ty())
            && let Some(id) = selector(tcx, tr.args.type_at(1))
        {
            println!(
                "selector_from\t{}\t{}",
                tcx.def_path(id).to_string_no_crate_verbose(),
                location(tcx, tcx.def_span(def))
            );
        }
        return false;
    };
    let owner = match tr.self_ty().kind() {
        ty::Slice(t) if t.is_integral() || t.is_bool() || t.is_char() || t.is_floating_point() => t.to_string(),
        ty::Str => "str".into(),
        _ => return false,
    };
    let arg = tr.args.type_at(1);
    if !matches!(arg.kind(),ty::Adt(adt,_) if adt.did().is_local()) {
        return false;
    }
    let site = location(tcx, tcx.def_span(def));
    if let Some(id) = selector(tcx, arg)
        && let Some((method, via)) = conversion(tcx, def, arg)
        && let Some(name) = tcx.def_ident_span(method)
        && let Some(decl) = tcx.def_ident_span(id)
    {
        println!(
            "selector_impl\t{}\t{op}\t{owner}\t{site}\t{}\t{}\t{via}\t{}",
            tcx.def_path(id).to_string_no_crate_verbose(),
            location(tcx, decl),
            location(tcx, name),
            tcx.item_name(method)
        );
    } else {
        println!("selector_refused\t{op}\t{site}");
    }
    true
}

// Explicit trait calls cannot use Rattle's checked bracket dispatch.
// Include resolved calls in macros, even though they need no source edits.
pub fn access<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let (def, kind) = match e.kind {
        ExprKind::Index(..) => (ck.type_dependent_def_id(e.hir_id), "bracket"),
        ExprKind::MethodCall(path, ..) if matches!(path.ident.name.as_str(), "index" | "index_mut") => {
            (ck.type_dependent_def_id(e.hir_id), "method")
        }
        ExprKind::Path(ref path) => {
            let Res::Def(DefKind::AssocFn, id) = ck.qpath_res(path, e.hir_id) else { return };
            (Some(id), "explicit")
        }
        _ => return,
    };
    let Some(def) = def else { return };
    let Some(tr) = tcx.trait_of_assoc(def) else { return };
    if Some(tr) != tcx.lang_items().index_trait() && Some(tr) != tcx.lang_items().index_mut_trait() {
        return;
    }
    let args = ck.node_args(e.hir_id);
    if args.len() >= 2
        && matches!(args.type_at(0).kind(), ty::Slice(_) | ty::Str)
        && let ty::Adt(adt, _) = args.type_at(1).kind()
        && tcx.lang_items().index_trait().is_some_and(|tr| tr.krate != adt.did().krate)
    {
        let id = adt.did();
        let path = tcx.def_path(id).to_string_no_crate_verbose();
        if id.is_local() {
            println!("selector_use\t{path}\t{kind}");
        } else if kind != "bracket" {
            println!("selector_external\t{}{path}\t{kind}", tcx.crate_name(id.krate));
        }
    }
}
