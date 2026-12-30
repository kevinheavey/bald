//! `rayon::current_thread_index().is_some() && c`, where it only chooses between the same iterator run in
//! parallel and in order. No caller can see which it was, so `c` alone chooses.
use crate::exprs::Cx;
use crate::parallel::serial_name;
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, LogicalOp};
use rustc_middle::ty;

impl<'tcx> Cx<'_, 'tcx> {
    /// The rest of a condition that asks whether this thread is one of a pool.
    pub fn without_pool(&mut self, cond: ExprId, then: ExprId, other: ExprId) -> Option<ExprId> {
        let ExprKind::LogicalOp { op: LogicalOp::And, lhs, rhs } = self.thir[self.peel(cond)].kind else { return None };
        let rest = match (self.asks_pool(lhs), self.asks_pool(rhs)) {
            (true, false) => rhs,
            (false, true) => lhs,
            _ => return None,
        };
        (self.et(then) == self.et(other) && self.same_chain(then, other)).then_some(rest)
    }

    fn asks_pool(&self, e: ExprId) -> bool {
        let Some((name, args)) = self.lookup_call(e) else { return false };
        name == "Option::is_some"
            && self.path_called(self.borrowed_arg(args[0])).is_some_and(|c| c.0.ends_with("::current_thread_index"))
    }

    /// The full path of the function that is called, and the arguments.
    fn path_called(&self, e: ExprId) -> Option<(String, Vec<ExprId>)> {
        let ExprKind::Call { fun, args, .. } = &self.thir[self.peel(e)].kind else { return None };
        let ty::FnDef(def, _) = self.et(*fun).kind() else { return None };
        Some((self.tr.path(*def), args.to_vec()))
    }

    /// The variable that an expression is, or refers to.
    fn variable_of(&self, e: ExprId) -> Option<HirId> {
        let e = self.borrowed_arg(e);
        match &self.thir[e].kind {
            ExprKind::VarRef { id } => Some(id.0),
            ExprKind::UpvarRef { var_hir_id, .. } => Some(var_hir_id.0),
            ExprKind::Deref { arg } | ExprKind::PointerCoercion { source: arg, .. } => self.variable_of(*arg),
            ExprKind::Call { .. } => match self.lookup_call(e) {
                Some((name, args)) if name == "Deref::deref" => self.variable_of(args[0]),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether `par` is the parallel form of the iterator `seq`, with the same closures over the same list.
    fn same_chain(&mut self, par: ExprId, seq: ExprId) -> bool {
        let (par, seq) = (self.borrowed_arg(par), self.borrowed_arg(seq));
        if let (Some(a), Some(b)) = (self.variable_of(par), self.variable_of(seq)) {
            let t = self.et(par).peel_refs();
            return a == b && (!t.is_closure() || self.closure_of(par).is_ok_and(|clo| !self.closure_acts(&clo)));
        }
        let thir = self.thir.clone();
        match (&thir[self.peel(par)].kind, &thir[self.peel(seq)].kind) {
            (ExprKind::NamedConst { def_id: a, args: of, .. }, ExprKind::NamedConst { def_id: b, args: other, .. }) => {
                a == b && of == other
            }
            (ExprKind::Literal { lit: a, neg: x }, ExprKind::Literal { lit: b, neg: y }) => a.node == b.node && x == y,
            (ExprKind::Call { .. }, ExprKind::Call { .. }) => {
                let (Some((own, mut given)), Some((name, args))) = (self.path_called(par), self.lookup_call(seq))
                else {
                    return false;
                };
                let of = if own.starts_with("bald_par::Par::") {
                    given.remove(0);
                    match own.rsplit("::").next() {
                        Some("chunks") => "slice::chunks".to_owned(),
                        Some("iter") => "slice::iter".to_owned(),
                        Some("into_iter") => "IntoIterator::into_iter".to_owned(),
                        _ => return false,
                    }
                } else {
                    match self.lookup_call(par) {
                        Some((name, _)) => serial_name(&name),
                        None => return false,
                    }
                };
                let known = [
                    "slice::chunks",
                    "slice::iter",
                    "IntoIterator::into_iter",
                    "Iterator::enumerate",
                    "Iterator::map",
                    "Iterator::filter",
                    "Iterator::filter_map",
                    "Iterator::collect",
                ];
                known.contains(&of.as_str())
                    && of == name
                    && given.len() == args.len()
                    && given.iter().zip(&args).all(|(&a, &b)| self.same_chain(a, b))
            }
            _ => false,
        }
    }
}
