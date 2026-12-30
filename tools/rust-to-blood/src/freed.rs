//! An arm that gives the place of its subject another value in one of its branches:
//! `Some(list) => if full { self.list = None } else { list.push(x) }`.
//!
//! The arm took the value out of the place and puts it back at its end. If its last `if` or
//! `match` has such an assignment, each branch of that ends with what puts the value back, but for
//! those that assign.
use crate::exprs::Cx;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{Expr, ExprId, ExprKind, StmtKind, Thir};

/// Whether `e` is the last thing that the block of an arm does.
fn ends_arm(thir: &Thir<'_>, e: ExprId) -> bool {
    let last = |body: ExprId| {
        let mut at = body;
        loop {
            if at == e {
                return true;
            }
            at = match &thir[at].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::NeverToAny { source } => *source,
                ExprKind::Block { block } => match (thir[*block].expr, thir[*block].stmts.last()) {
                    (Some(e), _) => e,
                    (None, Some(&s)) => match &thir[s].kind {
                        StmtKind::Expr { expr, .. } => *expr,
                        StmtKind::Let { .. } => return false,
                    },
                    (None, None) => return false,
                },
                _ => return false,
            }
        }
    };
    thir.arms.iter().any(|a| last(a.body))
        || thir.exprs.iter().any(|x| match &x.kind {
            ExprKind::If { then, else_opt, .. } => last(*then) || else_opt.is_some_and(last),
            _ => false,
        })
}

/// The places that an expression assigns to.
struct Assigned<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    found: Vec<ExprId>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Assigned<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'a Expr<'tcx>) {
        if let ExprKind::Assign { lhs, .. } = &e.kind {
            self.found.push(*lhs);
        }
        walk_expr(self, e);
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether an assignment to this place overwrites what the arm took out.
    fn overwrites(&mut self, lhs: ExprId, at: usize) -> bool {
        let taken = std::mem::take(&mut self.refills[at].1);
        let place = self.trial(|cx| cx.buffer(|cx| cx.place(lhs)));
        self.refills[at].1 = taken;
        place.is_ok_and(|(lines, place)| lines.is_empty() && self.refills[at].1.starts_with(&format!("{place} = ")))
    }

    /// The refill of the arm that `e` ends, if some branches of it overwrite the place.
    pub fn frees_place(&mut self, e: ExprId) -> Option<usize> {
        let (at, level) = self.arm_taken?;
        let thir = self.thir.clone();
        let branches = match &thir[e].kind {
            ExprKind::If { else_opt, .. } => else_opt.is_some(),
            ExprKind::Match { .. } => true,
            _ => false,
        };
        if !branches
            || level != self.nest.len()
            || self.exits.contains(&e)
            || self.refills.get(at).is_none_or(|r| r.1.is_empty() || r.0 != self.loops.len())
            || !ends_arm(&thir, e)
        {
            return None;
        }
        let mut assigned = Assigned { thir: &thir, found: Vec::new() };
        assigned.visit_expr(&thir[e]);
        assigned.found.into_iter().any(|lhs| self.overwrites(lhs, at)).then_some(at)
    }
}
