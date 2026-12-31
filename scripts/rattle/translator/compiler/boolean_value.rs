//! Inherent integer newtype constants over one boolean parameter.
//! Evaluate both possible instantiations, including after forwarding.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, boolean, hir, location, ty};
use hir::def_id::DefId;
use rustc_middle::{mir::UnevaluatedConst, ty::consts::ConstExt};

fn subject(tcx: TyCtxt<'_>, id: DefId) -> Option<(DefId, DefId)> {
    if !matches!(tcx.def_kind(id), DefKind::AssocConst { .. }) {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
    let target = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
    let owner = boolean::parameter(tcx, target)?;
    if tcx.generics_of(imp).count() != 1
        || tcx.generics_of(id).count() != 1
        || tcx.type_of(id).instantiate_identity().skip_norm_wip() != target
    {
        return None;
    }
    let adt = tcx.adt_def(owner);
    if !adt.is_struct() || adt.has_dtor(tcx) {
        return None;
    }
    let [field] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    if !tcx.type_of(field.did).instantiate_identity().skip_norm_wip().is_integral() {
        return None;
    }
    Some((imp, owner))
}

pub fn read(tcx: TyCtxt<'_>, ck: &TypeckResults<'_>, node: hir::HirId, id: DefId, form: &str) {
    let Some((_, owner)) = subject(tcx, id) else { return };
    let args = ck.node_args(node);
    let flag = args
        .first()
        .and_then(|arg| arg.as_const())
        .and_then(|v| v.try_to_value())
        .and_then(|v| v.try_to_scalar()?.try_to_scalar_int().ok())
        .and_then(|bits| bits.try_to_bool().ok());
    let value = match flag {
        Some(false) => "false",
        Some(true) => "true",
        None => "generic",
    };
    let caller = boolean::name(tcx, node.owner.def_id.to_def_id());
    println!("boolean_read\t{}::{}\t{form}\t{value}\t{caller}", boolean::name(tcx, owner), tcx.item_name(id));
}

pub fn declaration<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, body: &hir::Expr<'tcx>) -> Option<()> {
    let (imp, owner) = subject(tcx, id)?;
    if !owner.is_local()
        || tcx.parent(owner) != tcx.parent(imp)
        || tcx.def_span(imp).from_expansion()
        || tcx.def_ident_span(id)?.from_expansion()
        || body.span.from_expansion()
    {
        return None;
    }
    let ck = tcx.typeck(id.expect_local());
    let role = match body.kind {
        ExprKind::Call(func, [input])
            if !func.span.from_expansion()
                && !input.span.from_expansion()
                && ck.expr_adjustments(input).is_empty()
                && let ExprKind::Path(ref q) = func.kind
                && matches!(ck.qpath_res(q,func.hir_id),Res::SelfCtor(d) if d==imp)
                && let ExprKind::Lit(n) = input.kind
                && matches!(n.node, rustc_ast::LitKind::Int(..))
                && ck.expr_ty(input).is_integral() =>
        {
            "literal".to_string()
        }
        ExprKind::Path(ref q)
            if let Res::Def(DefKind::AssocConst { .. }, dependency) = ck.qpath_res(q, body.hir_id)
                && let Some(tr) = tcx.trait_of_assoc(dependency)
                && tr.is_local()
                && tcx.item_name(tr).as_str().starts_with("__BaldValue") =>
        {
            format!("{}::{}", tcx.item_name(tr), tcx.item_name(dependency))
        }
        _ => return None,
    };
    let env = ty::TypingEnv::fully_monomorphized();
    let bits = |b| {
        let args = tcx.mk_args(&[ty::Const::from_bool(tcx, b).into()]);
        let ty = tcx.type_of(id).instantiate(tcx, args).skip_norm_wip();
        let instance = UnevaluatedConst::new(id, args);
        tcx.const_eval_resolve(env, instance, tcx.def_span(id)).ok()?.try_to_bits_for_ty(tcx, env, ty)
    };
    let ty = tcx
        .type_of(tcx.adt_def(owner).non_enum_variant().fields.raw.first()?.did)
        .instantiate_identity()
        .skip_norm_wip();
    println!(
        "boolean_value\t{role}\t{}::{}\t{ty}\t{}\t{}\t{}\t{}",
        boolean::name(tcx, owner),
        tcx.item_name(id),
        bits(false)?,
        bits(true)?,
        location(tcx, tcx.def_span(imp)),
        location(tcx, tcx.def_ident_span(id)?)
    );
    Some(())
}
