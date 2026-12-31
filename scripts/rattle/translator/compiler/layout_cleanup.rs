//! Recognize control flow guarding destruction of the queried element type.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, hir, ty};
use rustc_span::sym;

// A second operand of && must not add a new side effect on a type for
// which only Rattle takes the slow path.
fn comparison<'tcx>(ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> bool {
    let ExprKind::Binary(op, a, b) = e.kind else { return false };
    use hir::BinOpKind::*;
    matches!(op.node, Eq | Ne | Lt | Le | Gt | Ge)
        && ck.type_dependent_def_id(e.hir_id).is_none()
        && [a, b].into_iter().all(|arg| {
            if arg.span.from_expansion() || !ck.expr_ty(arg).is_integral() || !ck.expr_adjustments(arg).is_empty() {
                return false;
            }
            match arg.kind {
                ExprKind::Lit(_) | ExprKind::Path(_) => true,
                ExprKind::Field(base, _) => {
                    matches!(base.kind, ExprKind::Path(_))
                        && ck.expr_adjustments(base).iter().all(|a| {
                            matches!(a.kind, ty::adjustment::Adjust::Deref(ty::adjustment::DerefAdjustKind::Builtin))
                        })
                }
                _ => false,
            }
        })
}

// needs_drop is a one-way guarantee. Rattle can answer true more often
// than rustc. Restrict the move to direct cleanup guards and distinguish
// those sites in the report. This checks the dispatch of the cleanup,
// not the effects of iterating the container or executing a callback.
fn cleanup<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    wrapper: bool,
) -> Option<ty::Ty<'tcx>> {
    let (id, args) = match e.kind {
        ExprKind::Block(b, _) => {
            return match (b.stmts, b.expr) {
                ([], Some(t)) => cleanup(tcx, ck, t, wrapper),
                ([s], None) if let hir::StmtKind::Semi(t) | hir::StmtKind::Expr(t) = s.kind => {
                    cleanup(tcx, ck, t, wrapper)
                }
                _ => None,
            };
        }
        ExprKind::If(_, yes, None) if wrapper => return cleanup(tcx, ck, yes, wrapper),
        ExprKind::DropTemps(t) if wrapper => return cleanup(tcx, ck, t, wrapper),
        ExprKind::Match(_, [arm], hir::MatchSource::ForLoopDesugar) if wrapper => {
            let ExprKind::Loop(block, _, hir::LoopSource::ForLoop, _) = arm.body.kind else { return None };
            let [stmt] = block.stmts else { return None };
            let (hir::StmtKind::Expr(m) | hir::StmtKind::Semi(m)) = stmt.kind else { return None };
            let ExprKind::Match(_, [_, some], hir::MatchSource::ForLoopDesugar) = m.kind else { return None };
            return cleanup(tcx, ck, some.body, wrapper);
        }
        ExprKind::Call(f, [arg]) => {
            let from = if let ExprKind::Cast(x, _) = arg.kind { x } else { arg };
            if !matches!(from.kind, ExprKind::Path(..)) {
                return None;
            }
            let ty::FnDef(d, args) = *ck.expr_ty(f).kind() else { return None };
            (d, args.skip_binder())
        }
        ExprKind::MethodCall(_, _, [], _) => (ck.type_dependent_def_id(e.hir_id)?, ck.node_args(e.hir_id)),
        _ => return None,
    };
    if [sym::mem_drop, sym::ptr_drop_in_place, sym::ptr_drop_in_place_self]
        .iter()
        .any(|&item| tcx.is_diagnostic_item(item, id))
    {
        let mut types = args.types();
        let result = types.next()?;
        return types.next().is_none().then_some(result);
    }
    if wrapper
        && id.is_local()
        && matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false })))
        && let Some(body) = tcx.hir_maybe_body_owned_by(id.expect_local())
    {
        let element = cleanup(tcx, tcx.typeck(id.expect_local()), body.value, false)?;
        Some(ty::EarlyBinder::bind(tcx, element).instantiate(tcx, args).skip_norm_wip())
    } else {
        None
    }
}

pub fn guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    expected: ty::Ty<'tcx>,
) -> bool {
    let mut condition = e;
    if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
        && let ExprKind::Binary(op, a, b) = parent.kind
        && op.node == hir::BinOpKind::And
        && a.hir_id == e.hir_id
        && comparison(ck, b)
    {
        condition = parent;
    }
    if let hir::Node::Expr(parent) = tcx.parent_hir_node(condition.hir_id)
        && let ExprKind::DropTemps(_) = parent.kind
    {
        condition = parent;
    }
    let hir::Node::Expr(branch) = tcx.parent_hir_node(condition.hir_id) else { return false };
    let ExprKind::If(test, yes, no) = branch.kind else { return false };
    if test.hir_id != condition.hir_id || branch.span.from_expansion() {
        return false;
    }
    let Some(no) = no else { return cleanup(tcx, ck, yes, true) == Some(expected) };
    // An optional drop callback, as used for type-erased storage.
    let ExprKind::Call(f, [arg]) = yes.peel_blocks().kind else { return false };
    let ExprKind::Closure(fun) = arg.kind else { return false };
    let none = no.peel_blocks();
    let variant = |expr: &hir::Expr<'_>| {
        let ExprKind::Path(ref q) = expr.kind else { return None };
        let Res::Def(DefKind::Ctor(..), d) = ck.qpath_res(q, expr.hir_id) else { return None };
        Some(tcx.parent(d))
    };
    tcx.lang_items().option_some_variant().is_some()
        && variant(f) == tcx.lang_items().option_some_variant()
        && variant(none) == tcx.lang_items().option_none_variant()
        && cleanup(tcx, ck, tcx.hir_body(fun.body).value, false) == Some(expected)
}
