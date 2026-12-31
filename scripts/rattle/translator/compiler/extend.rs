//! Follow Extend inputs through standard iterator adapters. Keep
//! implementation selection separate from rewriting a generic body.
use super::*;
use forward::{id, slot};
use hir::def_id::DefId;

pub(super) fn is_extend(tcx: TyCtxt<'_>, tr: DefId) -> bool {
    tcx.lang_items().iterator_trait().is_some_and(|it| tr.krate == it.krate)
        && tcx.def_path(tr).to_string_no_crate_verbose() == "::iter::traits::collect::Extend"
}

pub(super) fn declaration(tcx: TyCtxt<'_>, imp: DefId, tr: DefId) {
    if is_extend(tcx, tr) {
        for m in tcx.associated_items(imp).in_definition_order() {
            if tcx.item_name(m.def_id).as_str() == "extend" && m.trait_item_def_id().is_some() {
                println!("extend_impl\t{}\t{}", id(tcx, m.def_id), slot(tcx, m.def_id));
            }
        }
    }
}

// True only for T::IntoIter (T is the method's iterator parameter),
// possibly under standard Map or Copied adapters.
fn derived<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, index: u32) -> bool {
    match t.kind() {
        ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) => {
            tcx.trait_of_assoc(*def_id).is_some_and(|tr| tcx.is_diagnostic_item(rustc_span::sym::IntoIterator, tr))
                && tcx.item_name(*def_id).as_str() == "IntoIter"
                && matches!(args.type_at(0).kind(), ty::Param(p) if p.index == index)
        }
        ty::Adt(adt, args) if tcx.lang_items().iterator_trait().is_some_and(|it| it.krate == adt.did().krate) => {
            matches!(
                tcx.def_path(adt.did()).to_string_no_crate_verbose().as_str(),
                "::iter::adapters::map::Map" | "::iter::adapters::copied::Copied"
            ) && derived(tcx, args.type_at(0), index)
        }
        _ => false,
    }
}

fn input_index(tcx: TyCtxt<'_>, owner: DefId) -> Option<u32> {
    if tcx.def_kind(owner) != DefKind::AssocFn || tcx.item_name(owner).as_str() != "extend" {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(owner)? else { return None };
    if !is_extend(tcx, tcx.impl_trait_ref(imp).skip_binder().def_id) {
        return None;
    }
    let [param] = tcx.generics_of(owner).own_params.as_slice() else { return None };
    matches!(param.kind, ty::GenericParamDefKind::Type { .. }).then_some(param.index)
}

// A generic function can observe the type of its input without ever
// selecting a trait method on it. Account for every expression carrying
// the input or one of the adapted iterators. In particular these values
// must not escape to type_name_of_val or to a user callback.
pub(super) fn flow<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let enclosing = tcx.typeck_root_def_id_local(owner).to_def_id();
    let index = input_index(tcx, enclosing)?;
    let t = ck.expr_ty(e);
    let input = matches!(t.kind(), ty::Param(p) if p.index == index);
    if !input && !derived(tcx, t, index) {
        return None;
    }
    let from = match e.kind {
        ExprKind::Path(ref q) if matches!(ck.qpath_res(q, e.hir_id), Res::Local(_)) => {
            if input {
                "input".into()
            } else {
                "local".into()
            }
        }
        ExprKind::MethodCall(seg, ..) if !input => location(tcx, seg.ident.span),
        _ => "other".into(),
    };
    let to = match tcx.parent_hir_node(e.hir_id) {
        hir::Node::Expr(hir::Expr { kind: ExprKind::MethodCall(seg, receiver, args, _), .. }) => {
            let at = location(tcx, seg.ident.span);
            if receiver.hir_id == e.hir_id {
                format!("receiver:{at}")
            } else if matches!(*args, [arg] if arg.hir_id == e.hir_id) {
                format!("argument:{at}")
            } else {
                "other".into()
            }
        }
        hir::Node::LetStmt(local)
            if local.ty.is_none()
                && matches!(local.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None)) =>
        {
            "let".into()
        }
        _ => "other".into(),
    };
    println!("extend_flow\t{}\t{from}\t{to}", id(tcx, enclosing));
    Some(())
}

fn input_fold<'tcx>(tcx: TyCtxt<'tcx>, env: ty::TypingEnv<'tcx>, input: ty::Ty<'tcx>) -> Option<DefId> {
    let into = tcx.lang_items().into_iter_fn()?;
    let sig = tcx.fn_sig(into).instantiate(tcx, &[ty::GenericArg::from(input)]).skip_norm_wip();
    let actual = tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(sig.skip_binder().output())).ok()?;
    let ty::Adt(..) = actual.kind() else { return None };
    let tr = tcx.lang_items().iterator_trait()?;
    let next = tcx.associated_items(tr).in_definition_order().find(|m| tcx.item_name(m.def_id).as_str() == "next")?;
    let instance = ty::Instance::try_resolve(tcx, env, next.def_id, tcx.mk_args(&[actual.into()])).ok()??;
    let imp = tcx.impl_of_assoc(instance.def_id())?;
    let mut fold = None;
    for method in tcx.associated_items(imp).in_definition_order() {
        match tcx.item_name(method.def_id).as_str() {
            "fold" => fold = Some(method.def_id),
            // These can have independent overrides too.
            "map" | "copied" | "for_each" => return None,
            _ => {}
        }
    }
    fold
}

pub(super) fn usage<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    def: DefId,
    tr: DefId,
) -> Option<()> {
    let ExprKind::MethodCall(seg, _, values, _) = e.kind else { return None };
    let name = tcx.item_name(def);
    if !matches!(name.as_str(), "extend" | "into_iter" | "map" | "copied" | "size_hint" | "for_each") {
        return None;
    }
    let args = ck.node_args(e.hir_id);
    let enclosing = tcx.typeck_root_def_id_local(owner).to_def_id();
    let index = input_index(tcx, enclosing);
    if name.as_str() == "extend" && is_extend(tcx, tr) && args.len() == 3 {
        let [expr] = values else { return None };
        let input = args.type_at(2);
        let env = ty::TypingEnv::post_analysis(tcx, owner);
        let target = ty::Instance::try_resolve(tcx, env, def, args).ok()??.def_id();
        if !target.is_local() || !ck.expr_adjustments(expr).is_empty() {
            return None;
        }
        let at = location(tcx, seg.ident.span);
        if index.is_some_and(|index| derived(tcx, input, index)) {
            println!("extend_op\t{}\t{at}\textend\t{}", id(tcx, enclosing), id(tcx, target));
        } else if let Some(fold) = input_fold(tcx, env, input) {
            println!("extend_root\t{at}\t{}\t{}", id(tcx, target), id(tcx, fold));
        }
        return Some(());
    }
    let index = index?;
    let receiver = args.first()?.as_type()?;
    if tcx.lang_items().into_iter_fn() == Some(def) && matches!(receiver.kind(), ty::Param(p) if p.index == index)
        || tcx.lang_items().iterator_trait() == Some(tr) && derived(tcx, receiver, index)
    {
        println!("extend_op\t{}\t{}\t{name}\t-", id(tcx, enclosing), location(tcx, seg.ident.span));
    }
    Some(())
}
