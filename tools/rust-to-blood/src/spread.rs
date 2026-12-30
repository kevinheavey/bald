//! `f(if c { a } else { b }, x)` for two `&mut`: the call is written in each branch.
//!
//! Nothing comes before the `if`, so the order stays as it is.
use crate::exprs::{Cx, braces};
use crate::host::Dropped;
use crate::tr::R;
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty;
use std::rc::Rc;

pub struct Spread<'tcx> {
    thir: Rc<Thir<'tcx>>,
    call: ExprId,
    choice: ExprId,
    /// What the branch that is written gives.
    part: ExprId,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The `if` that chooses the first argument.
    fn chosen_first(&self, args: &[ExprId]) -> Option<ExprId> {
        let first = self.peel(*args.first()?);
        let inner = match self.thir[first].kind {
            ExprKind::Borrow { arg, .. } => match self.thir[self.peel(arg)].kind {
                ExprKind::Deref { arg } => self.peel(arg),
                _ => return None,
            },
            _ => first,
        };
        (crate::pats::is_mut_ref(self.et(inner)) && matches!(self.thir[inner].kind, ExprKind::If { .. }))
            .then_some(inner)
    }

    pub fn spread_call(&mut self, call: ExprId, args: &[ExprId]) -> R<Option<String>> {
        let Some(choice) = self.chosen_first(args) else { return Ok(None) };
        if self.spreads.iter().any(|s| Rc::ptr_eq(&s.thir, &self.thir) && s.call == call) {
            return Ok(None);
        }
        let ExprKind::If { cond, then, else_opt: Some(other), .. } = self.thir[choice].kind else { return Ok(None) };
        let (then, other, t) = (self.peel(then), self.peel(other), self.et(call));
        let place = |e: ExprId| {
            matches!(self.thir[e].kind, ExprKind::Borrow { .. } | ExprKind::Deref { .. } | ExprKind::VarRef { .. })
        };
        let binds = self
            .thir
            .exprs
            .iter()
            .any(|e| matches!(e.kind, ExprKind::Let { .. }) && self.span(cond).contains(e.span.source_callsite()));
        if !place(then) || !place(other) || binds || self.tr.refers(t) || self.tr.dropped(t) != Dropped::Never {
            return Ok(None);
        }
        let Some(cond) = self.cond(cond)? else { return Ok(None) };
        let span = self.span(call);
        let mut branches = Vec::new();
        for part in [then, other] {
            let (vars, thir) = (self.vars.clone(), self.thir.clone());
            self.spreads.push(Spread { thir, call, choice, part });
            let done = self.buffer(|cx| {
                let (open, held) = (cx.refills.len(), cx.held.len());
                let value = cx.val(call)?;
                let value = cx.close(open, held, (!t.is_unit()).then_some((value.clone(), call)))?.or(Some(value));
                cx.push(value.unwrap());
                Ok(())
            });
            self.spreads.pop();
            self.vars = vars;
            branches.push(braces(&done?.0));
        }
        let text = format!("if {cond} {} else {}", branches[0], branches[1]);
        if matches!(t.kind(), ty::Tuple(ts) if ts.is_empty()) {
            self.push(text);
            return Ok(Some("()".into()));
        }
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("done", &shown, &text);
        Ok(Some(self.passed(&name, t)))
    }

    /// What stands for the `if` at `e` in the branch that is written.
    pub fn spread_part(&self, e: ExprId) -> Option<ExprId> {
        let spread = self.spreads.last()?;
        (Rc::ptr_eq(&spread.thir, &self.thir) && spread.choice == e).then_some(spread.part)
    }
}
