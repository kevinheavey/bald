//! A body supplied by a Rust binding crate is still Rust code.
//! Capture a small, closed expression language after macro expansion.
//! The caller checks the actual runtime and const-evaluation MIR of the
//! resolved function again after compiling the generated provider.
use super::{
    DefKind, ExprKind, Res, TyCtxt, TypeckResults,
    bindings::{integer, modules},
    hir, projection, ty,
};
use hir::def_id::DefId;
use rustc_attr_ir::InlineAttr;

pub(super) fn primitive(t: ty::Ty<'_>) -> bool {
    integer(t) || matches!(t.kind(), ty::Bool)
}

pub(super) fn settings(tcx: TyCtxt<'_>, id: DefId) -> Option<(&'static str, &'static str)> {
    if tcx.def_kind(id) != DefKind::Fn
        || tcx.is_foreign_item(id)
        || !tcx.visibility(id).is_public()
        || tcx.generics_of(id).count() != 0
    {
        return None;
    }
    let attrs = tcx.codegen_fn_attrs(id);
    if attrs.symbol_name.is_some()
        || attrs.linkage.is_some()
        || attrs.link_section.is_some()
        || !attrs.target_features.is_empty()
        || !attrs.flags.is_empty()
    {
        return None;
    }
    let inline = match attrs.inline {
        InlineAttr::Hint => "inline",
        InlineAttr::None => "plain",
        _ => return None,
    };
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    let abi = match sig.abi() {
        rustc_abi::ExternAbi::Rust => "Rust",
        rustc_abi::ExternAbi::C { unwind: false } => "C",
        _ => return None,
    };
    (!sig.c_variadic()).then_some((inline, abi))
}

fn header(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    let (inline, abi) = settings(tcx, id)?;
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().no_bound_vars()?;
    if !tcx.is_const_fn(id)
        || !sig.safety().is_safe()
        || !primitive(sig.output())
        || !sig.inputs().iter().all(|&t| primitive(t))
    {
        return None;
    }
    let args = sig.inputs().iter().map(ToString::to_string).collect::<Vec<_>>().join(",");
    Some(format!("{}\t{}\t{inline}\t{abi}\t{args}\t{}", modules(tcx, id)?, tcx.item_name(id), sig.output()))
}

pub(super) fn expr<'tcx>(ck: &TypeckResults<'tcx>, params: &[hir::HirId], e: &hir::Expr<'tcx>) -> Option<String> {
    let ty = ck.expr_ty(e);
    if !primitive(ty) || !ck.expr_adjustments(e).is_empty() || ck.type_dependent_def_id(e.hir_id).is_some() {
        return None;
    }
    match &e.kind {
        ExprKind::Path(path) => {
            let Res::Local(binding) = ck.qpath_res(path, e.hir_id) else { return None };
            let i = params.iter().position(|&p| p == binding)?;
            Some(format!("v{i}"))
        }
        ExprKind::Lit(lit) => match lit.node {
            rustc_ast::LitKind::Bool(b) => Some(b.to_string()),
            rustc_ast::LitKind::Int(v, _) if integer(ty) => Some(format!("{}{ty}", v.get())),
            _ => None,
        },
        ExprKind::Binary(op, a, b) => {
            Some(format!("({} {} {})", expr(ck, params, a)?, op.node.as_str(), expr(ck, params, b)?))
        }
        ExprKind::Unary(op @ (hir::UnOp::Neg | hir::UnOp::Not), x) => {
            Some(format!("({}{})", op.as_str(), expr(ck, params, x)?))
        }
        ExprKind::Cast(x, _) if integer(ty) => Some(format!("({} as {ty})", expr(ck, params, x)?)),
        _ => None,
    }
}

pub(super) fn supply(tcx: TyCtxt<'_>, id: hir::def_id::LocalDefId) -> Option<String> {
    let signature = header(tcx, id.to_def_id())?;
    let body = tcx.hir_body_owned_by(id);
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    if !block.stmts.is_empty() || !matches!(block.rules, hir::BlockCheckMode::DefaultBlock) {
        return None;
    }
    let mut params = vec![];
    for p in body.params {
        let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = p.pat.kind else { return None };
        params.push(binding);
    }
    let term = expr(tcx.typeck(id), &params, block.expr?)?;
    Some(format!("expression\t{signature}\t{term}"))
}

pub(super) fn demand(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    let signature = header(tcx, id)?;
    let operations = projection::operations(tcx, id)?;
    let ctfe = projection::body_hash(tcx, tcx.mir_for_ctfe(id).clone())?;
    Some(format!("inline\t{signature}\t{operations}\t{ctfe}"))
}
