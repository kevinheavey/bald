//! Integer default constants for a private trait with a closed set of
//! concrete implementations. Resolve Self projections in the trait's
//! environment before moving any expression to a concrete implementation.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, hir, location, ty,
};
use hir::def_id::DefId;
use rustc_middle::mir::UnevaluatedConst;
use std::collections::BTreeSet;

fn eligible(tcx: TyCtxt<'_>, tr: DefId) -> bool {
    let vis = tcx.effective_visibilities(());
    tr.is_local()
        && tcx.def_kind(tr) == DefKind::Trait
        && !vis.is_reachable(tr.expect_local())
        && !vis.is_exported(tr.expect_local())
        && tcx.def_kind(tcx.parent(tr)) == DefKind::Mod
        && tcx.generics_of(tr).count() == 1
        && !tcx.def_span(tr).from_expansion()
        && tcx.all_impls(tr).all(|imp| {
            imp.is_local()
                && tcx.generics_of(imp).count() == 0
                && tcx.parent(imp) == tcx.parent(tr)
                && !tcx.def_span(imp).from_expansion()
                && tcx.impl_polarity(imp) == ty::ImplPolarity::Positive
        })
}

fn expression<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    out: &mut Vec<String>,
) -> Option<()> {
    if e.span.from_expansion() || !ck.expr_ty(e).is_integral() || !ck.expr_adjustments(e).is_empty() {
        return None;
    }
    match e.kind {
        ExprKind::Binary(_, a, b) if ck.type_dependent_def_id(e.hir_id).is_none() => {
            expression(tcx, ck, a, out)?;
            expression(tcx, ck, b, out)
        }
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) if ck.type_dependent_def_id(e.hir_id).is_none() => {
            expression(tcx, ck, a, out)
        }
        ExprKind::Lit(l) if matches!(l.node, rustc_ast::LitKind::Int(..)) => Some(()),
        ExprKind::Path(ref q) => {
            let Res::Def(DefKind::AssocConst { .. }, field) = ck.qpath_res(q, e.hir_id) else { return None };
            let parent = tcx.trait_of_assoc(field)?;
            let args = ck.node_args(e.hir_id);
            if !parent.is_local()
                || tcx.generics_of(parent).count() != 1
                || args.len() != 1
                || !matches!(args.type_at(0).kind(),ty::Param(p) if p.index==0)
            {
                return None;
            }
            out.push(format!(
                "{}\t{}\t{}\t{}",
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi()),
                tcx.def_path(parent).to_string_no_crate_verbose(),
                tcx.item_name(field)
            ));
            Some(())
        }
        _ => None,
    }
}

pub fn candidate(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<()> {
    let id = owner.to_def_id();
    if !matches!(tcx.def_kind(id), DefKind::AssocConst { .. }) || tcx.def_span(id).from_expansion() {
        return None;
    }
    let tr = tcx.trait_of_assoc(id)?;
    let body = tcx.hir_body_owned_by(owner).value;
    if !matches!(body.kind, ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(..))
        || !eligible(tcx, tr)
        || !tcx.type_of(id).instantiate_identity().skip_norm_wip().is_integral()
        || !tcx
            .all_impls(tr)
            .any(|imp| !tcx.associated_items(imp).in_definition_order().any(|a| a.trait_item_def_id() == Some(id)))
    {
        return None;
    }
    let mut refs = vec![];
    expression(tcx, tcx.typeck(owner), body, &mut refs)?;
    let key = tcx.def_path(id).to_string_no_crate_verbose();
    let at = location(tcx, tcx.def_ident_span(id)?);
    for r in refs {
        println!("integer_default\t{key}\t{at}\t{r}");
    }
    Some(())
}

pub struct Inspect(pub String);

fn values(tcx: TyCtxt<'_>, tr: DefId, id: DefId, key: &str) -> Option<()> {
    if !eligible(tcx, tr) || tcx.generics_of(id).count() != 1 {
        return None;
    }
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    if !ty.is_integral() {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    for imp in tcx.all_impls(tr) {
        let reference = tcx.impl_trait_ref(imp).skip_binder();
        if reference.def_id != tr || reference.args.len() != 1 {
            return None;
        }
        let explicit = tcx.associated_items(imp).in_definition_order().find(|a| a.trait_item_def_id() == Some(id));
        let selected = ty::Instance::try_resolve(tcx, env, id, reference.args).ok()??;
        if selected.def_id() != explicit.map_or(id, |a| a.def_id) {
            return None;
        }
        let instance = UnevaluatedConst::new(id, reference.args);
        let value = tcx.const_eval_resolve(env, instance, tcx.def_span(id)).ok()?.try_to_bits_for_ty(tcx, env, ty)?;
        println!(
            "value\t{key}\t{:?}\t{}\t{:?}\t{ty}\t{value}\t{}",
            tcx.def_path_hash(imp),
            location(tcx, tcx.def_span(imp)),
            reference.self_ty(),
            explicit.is_some()
        );
    }
    Some(())
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut targets = self.0.lines().collect::<BTreeSet<_>>();
        for item in tcx.hir_free_items() {
            let tr = item.owner_id.to_def_id();
            if tcx.def_kind(tr) != DefKind::Trait {
                continue;
            }
            for a in tcx.associated_items(tr).in_definition_order() {
                let id = a.def_id;
                if !matches!(tcx.def_kind(id), DefKind::AssocConst { .. }) {
                    continue;
                }
                let key = tcx.def_path(id).to_string_no_crate_verbose();
                if targets.remove(key.as_str()) && values(tcx, tr, id, &key).is_none() {
                    return Compilation::Stop;
                }
            }
        }
        if targets.is_empty() {
            println!("complete")
        }
        Compilation::Stop
    }
}
