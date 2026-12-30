//! `Vec::capacity`, whose number differs in Blood.
use crate::exprs::Cx;
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind, StmtKind};

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether an `if` only decides by a list's capacity to make room or to give it back, which nothing can see.
    pub fn only_shrinks(&self, cond: ExprId, then: ExprId) -> bool {
        let ExprKind::Block { block } = self.thir[self.peel(then)].kind else { return false };
        let block = &self.thir[block];
        let body = match (&block.stmts[..], block.expr) {
            ([], Some(e)) => e,
            ([one], None) => match self.thir[*one].kind {
                StmtKind::Expr { expr, .. } => expr,
                _ => return false,
            },
            _ => return false,
        };
        let sizes = ["Vec::shrink_to_fit", "Vec::reserve", "Vec::reserve_exact"];
        self.lookup_call(body).is_some_and(|(name, args)| {
            sizes.contains(&name.as_str())
                && !self.effects(self.borrowed_arg(args[0]))
                && args.iter().skip(1).all(|&a| self.asks_room(a).is_some())
        }) && self.asks_room(cond).is_some_and(|room| room)
    }

    /// Whether a condition asks for a capacity; none if it could do more than compare sizes.
    fn asks_room(&self, e: ExprId) -> Option<bool> {
        let e = self.peel(e);
        if let Some((name, args)) = self.lookup_call(e) {
            let method = name.rsplit("::").next().unwrap();
            return match method {
                "capacity" | "len" if name.starts_with("Vec::") => {
                    (!self.effects(self.borrowed_arg(args[0]))).then_some(method == "capacity")
                }
                "saturating_add" | "saturating_sub" | "saturating_mul" => {
                    Some(self.asks_room(args[0])? | self.asks_room(args[1])?)
                }
                _ => None,
            };
        }
        match self.thir[e].kind {
            ExprKind::Binary { op, lhs, rhs } if !matches!(op, BinOp::Div | BinOp::Rem) => {
                Some(self.asks_room(lhs)? | self.asks_room(rhs)?)
            }
            _ => (!self.effects(e)).then_some(false),
        }
    }
}
