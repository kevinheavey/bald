//! A direct standard FromIterator call on a collection of borrowed OS
//! strings can use the Rust-dialect helper. Check both the callee and its
//! full optimized loop against this toolchain's implementation.
use super::*;
use hir::def_id::DefId;
use rustc_span::sym;

fn ours(tcx: TyCtxt<'_>, tr: DefId) -> bool {
    tr.is_local() && tcx.def_path(tr).to_string_no_crate_verbose() == "::__rt_os_collect::FromPieces"
}

fn standard(tcx: TyCtxt<'_>) -> Option<DefId> {
    let tr = tcx.get_diagnostic_item(sym::FromIterator)?;
    tcx.associated_items(tr)
        .in_definition_order()
        .find(|item| item.is_fn() && tcx.item_name(item.def_id).as_str() == "from_iter")
        .map(|item| item.def_id)
}

pub(super) fn generated(tcx: TyCtxt<'_>, id: DefId) -> bool {
    if !id.is_local() || tcx.def_kind(id) != DefKind::AssocFn || tcx.item_name(id).as_str() != "__rt_join" {
        return false;
    }
    let Some((imp, DefKind::Impl { of_trait: true })) = tcx.assoc_parent(id) else {
        return false;
    };
    let tr = tcx.impl_trait_ref(imp).skip_binder().def_id;
    ours(tcx, tr) && tcx.parent(imp) == tcx.parent(tr)
}

fn shape<'tcx>(tcx: TyCtxt<'tcx>, args: ty::GenericArgsRef<'tcx>) -> Option<&'static str> {
    if args.len() != 3 {
        return None;
    }
    let target = args[0].as_type()?;
    let piece = args[1].as_type()?;
    let items = args[2].as_type()?;
    if bulk::kind(tcx, target, piece) != Some("os_ref") {
        return None;
    }
    match items.kind() {
        ty::Array(ty, _) if *ty == piece => Some("array"),
        _ if join::vector(tcx, items) == Some(piece) => Some("vector"),
        _ => None,
    }
}

fn resolve<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, method: DefId, args: ty::GenericArgsRef<'tcx>) -> Option<DefId> {
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let ty::InstanceKind::Item(id) = ty::Instance::try_resolve(tcx, env, method, args).ok()??.def else {
        return None;
    };
    (!ty::InstanceKind::Item(id).requires_caller_location(tcx)).then_some(id)
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else {
        return None;
    };
    let ExprKind::Path(ref path @ hir::QPath::TypeRelative(_, seg)) = f.kind else {
        return None;
    };
    if !matches!(seg.ident.name.as_str(), "from_iter" | "__rt_join")
        || !seg.args().is_empty()
        || [e.span, f.span, seg.ident.span].iter().any(|s| s.from_expansion())
    {
        return None;
    }
    let Res::Def(DefKind::AssocFn, target) = ck.qpath_res(path, f.hir_id) else {
        return None;
    };
    let args = ck.node_args(f.hir_id);
    let shape = shape(tcx, args)?;
    if ck.expr_ty(arg) != args.type_at(2) || !ck.expr_adjustments(arg).is_empty() || ck.expr_ty(e) != args.type_at(0) {
        return None;
    }
    let original = standard(tcx)?;
    let id = resolve(tcx, owner, original, args)?;
    if id.krate != tcx.get_diagnostic_item(sym::HashMap)?.krate {
        return None;
    }
    let (state, library, helper) = if target == original {
        ("standard", String::new(), String::new())
    } else if ours(tcx, tcx.trait_of_assoc(target)?) {
        let chosen = resolve(tcx, owner, target, args)?;
        if !generated(tcx, chosen) {
            return None;
        }
        ("translated", projection::operations(tcx, id)?, projection::operations(tcx, chosen)?)
    } else {
        return None;
    };
    println!(
        "os_collect\t{state}\t{}\t{}\t{shape}\t{:?}\t{library}\t{helper}",
        location(tcx, e.span),
        location(tcx, seg.ident.span),
        tcx.def_path_hash(id)
    );
    Some(())
}

pub(super) fn canonicalize<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, body: &mut rustc_middle::mir::Body<'tcx>) {
    projection::compare_calls(tcx, body, |(method, args), span| {
        if !method.is_local() || tcx.def_kind(method) != DefKind::AssocFn || !ours(tcx, tcx.trait_of_assoc(method)?) {
            return None;
        }
        let shape = shape(tcx, args)?;
        if !generated(tcx, resolve(tcx, owner, method, args)?) {
            return None;
        }
        let original = standard(tcx)?;
        let id = resolve(tcx, owner, original, args)?;
        println!("os_route\t{}\t{shape}\t{:?}", location(tcx, span), tcx.def_path_hash(id));
        Some((original, args))
    });
}
