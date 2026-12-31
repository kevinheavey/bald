//! Multiples of a width defined by a closed set of trait implementations.
//! Keep the const expression, and require rustc to evaluate each input
//! and check every product before replacing the private associated constant.
use super::{DefKind, ExprKind, LocalDefId, Res, Span, TyCtxt, TypeckResults, hir, location, ty};
use hir::def_id::DefId;
use std::collections::HashMap;

struct Product {
    start: Span,
    factor: u64,
    source: String,
    values: Vec<(String, u64)>,
    uses: Vec<(Span, String)>,
    function: bool,
    escape: bool,
}

#[derive(Default)]
pub struct Capture(HashMap<DefId, Product>);

fn body<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, function: bool) -> Option<&'tcx hir::Expr<'tcx>> {
    let value = tcx.hir_body_owned_by(owner).value;
    if !function {
        return Some(value);
    }
    let ExprKind::Block(block, _) = value.kind else { return None };
    if !tcx.item_name(owner.to_def_id()).as_str().starts_with("__sc")
        || !tcx.is_const_fn(owner)
        || !block.stmts.is_empty()
        || !tcx.hir_body_owned_by(owner).params.is_empty()
    {
        return None;
    }
    block.expr
}

impl Capture {
    pub fn register(&mut self, tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<()> {
        let id = owner.to_def_id();
        let function = match tcx.def_kind(id) {
            DefKind::AssocConst { .. } => false,
            DefKind::AssocFn if tcx.item_name(id).as_str().starts_with("__sc") => true,
            _ => return None,
        };
        let (parent, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
        let start = tcx.def_ident_span(owner)?;
        if start.from_expansion() || tcx.visibility(id).is_public() || tcx.generics_of(parent).count() != 1 {
            return None;
        }
        let product = body(tcx, owner, function)?;
        let ExprKind::Binary(op, multiplier, width) = product.kind else { return None };
        let ExprKind::Lit(n) = multiplier.kind else { return None };
        let rustc_ast::LitKind::Int(value, _) = n.node else { return None };
        let factor = u64::try_from(value.get()).ok()?;
        let ExprKind::Path(ref path) = width.kind else { return None };
        let ck = tcx.typeck(owner);
        if op.node != hir::BinOpKind::Mul
            || factor == 0
            || product.span.from_expansion()
            || ck.expr_ty(product) != tcx.types.usize
            || ck.expr_ty(width) != tcx.types.usize
            || ck.expr_ty(multiplier) != tcx.types.usize
            || ck.type_dependent_def_id(product.hir_id).is_some()
        {
            return None;
        }
        let Res::Def(DefKind::AssocConst { .. }, field) = ck.qpath_res(path, width.hir_id) else { return None };
        let tr = tcx.trait_of_assoc(field)?;
        let args = ck.node_args(width.hir_id);
        if !tr.is_local()
            || tcx.effective_visibilities(()).is_reachable(tr.expect_local())
            || args.len() != 1
            || !matches!(args.type_at(0).kind(), ty::Param(_))
        {
            return None;
        }
        let mut values = Vec::new();
        for imp in tcx.all_impls(tr) {
            if !imp.is_local() || tcx.generics_of(imp).count() != 0 {
                return None;
            }
            let item =
                tcx.associated_items(imp).in_definition_order().find(|a| a.trait_item_def_id() == Some(field))?;
            let value = tcx.const_eval_poly(item.def_id).ok()?.try_to_bits_for_ty(
                tcx,
                ty::TypingEnv::fully_monomorphized(),
                tcx.types.usize,
            )?;
            let value = u64::try_from(value).ok()?;
            factor.checked_mul(value)?;
            values.push((tcx.def_path(imp).to_string_no_crate_verbose(), value));
        }
        if values.is_empty() {
            return None;
        }
        values.sort();
        let source = tcx.def_path(field).to_string_no_crate_verbose();
        self.0.insert(id, Product { start, factor, source, values, uses: vec![], function, escape: false });
        Some(())
    }

    pub fn inspect<'tcx>(&mut self, tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, def: DefId) {
        if let Some(product) = self.0.get_mut(&def) {
            match context(tcx, ck, e, product.function) {
                Some(usage) if !e.span.from_expansion() => product.uses.push((e.span, usage)),
                _ => product.escape = true,
            }
        }
    }

    pub fn finish(self, tcx: TyCtxt<'_>) {
        for (_, product) in self.0 {
            if product.escape || product.uses.is_empty() {
                continue;
            }
            let record = if product.function { "scaled_function" } else { "scaled_constant" };
            for (site, usage) in product.uses {
                println!(
                    "{record}\t{}\t{}\t{}\t{}\t{}\t{:?}",
                    location(tcx, product.start),
                    location(tcx, site),
                    usage,
                    product.factor,
                    product.source,
                    product.values
                );
            }
        }
    }
}

fn context<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    function: bool,
) -> Option<String> {
    let value = if function {
        let hir::Node::Expr(call) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Call(f, []) = call.kind else { return None };
        if f.hir_id != e.hir_id {
            return None;
        }
        call
    } else {
        e
    };
    let hir::Node::Expr(parent) = tcx.parent_hir_node(value.hir_id) else { return None };
    if parent.span.from_expansion() || ck.expr_ty(value) != tcx.types.usize || !ck.expr_adjustments(value).is_empty() {
        return None;
    }
    match parent.kind {
        ExprKind::Binary(op, lhs, rhs)
            if matches!(
                op.node,
                hir::BinOpKind::Lt
                    | hir::BinOpKind::Le
                    | hir::BinOpKind::Gt
                    | hir::BinOpKind::Ge
                    | hir::BinOpKind::Eq
                    | hir::BinOpKind::Ne
            ) && ck.expr_ty(lhs) == tcx.types.usize
                && ck.expr_ty(rhs) == tcx.types.usize
                && ck.type_dependent_def_id(parent.hir_id).is_none() =>
        {
            Some(format!("{:?}:{}", op.node, value.hir_id == rhs.hir_id))
        }
        ExprKind::MethodCall(_, receiver, [arg], _)
            if value.hir_id == arg.hir_id && matches!(ck.expr_ty(receiver).kind(), ty::RawPtr(..)) =>
        {
            let method = ck.type_dependent_def_id(parent.hir_id)?;
            let (_, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(method)? else { return None };
            if method.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
                || !matches!(tcx.item_name(method).as_str(), "add" | "sub")
            {
                return None;
            }
            Some(format!("{}:{:?}", tcx.def_path(method).to_string_no_crate_verbose(), ck.expr_ty(receiver)))
        }
        _ => None,
    }
}
