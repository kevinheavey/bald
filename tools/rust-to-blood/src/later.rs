//! Variables that get their only value later, of a type that has no plain value: `let read; ..`.
//!
//! One is an `Option`, which lends its value.
use crate::exprs::{Cx, Var};
use crate::tr::R;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::Ty;
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    pub fn declare_later(&mut self, var: rustc_hir::HirId, name: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        let shown = self.tr.ty(t, span)?;
        let name = self.temp(name, &format!("Option<{shown}>"), ".None");
        self.vars.insert(var, Var::Text(format!("rs.payload<{shown}>({name})")));
        self.later.insert(var, name);
        Ok(())
    }

    /// The assignment of such a variable.
    pub fn assign_later(&mut self, lhs: ExprId, rhs: ExprId, span: Span) -> R<bool> {
        let mut e = lhs;
        while let ExprKind::Scope { value, .. } = self.thir[e].kind {
            e = value;
        }
        let ExprKind::VarRef { id } = self.thir[e].kind else { return Ok(false) };
        let Some(name) = self.later.get(&id.0).cloned() else { return Ok(false) };
        let t = self.et(rhs);
        let value = self.val(rhs)?;
        let value = self.hold(&value, t, "value", span)?;
        let value = self.passed(&value, t);
        self.push(format!("{name} = .Some({value})"));
        Ok(true)
    }
}
