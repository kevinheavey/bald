//! A `LazyCell` in a variable: an `Option` that is empty until the value is
//! first asked for, with the closure written out at each place that asks.
use crate::exprs::{Clo, Cx, Var, braces};
use crate::tr::R;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::Ty;
use rustc_span::Span;

#[derive(Clone)]
pub struct Lazy<'tcx> {
    slot: String,
    make: Clo<'tcx>,
    of: Ty<'tcx>,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `let x = LazyCell::new(f);`
    pub fn bind_lazy(&mut self, pat: &Pat<'tcx>, init: ExprId, span: Span) -> R<bool> {
        let PatKind::Binding { name, var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let Some((_, args)) = self.lookup_call(init).filter(|(name, _)| name == "LazyCell::new") else {
            return Ok(false);
        };
        let of = crate::models::generic_first(self.et(init));
        let make = self.closure_of(args[0])?;
        let shown = self.tr.ty(of, span)?;
        let slot = self.temp(name.as_str(), &format!("Option<{shown}>"), ".None");
        self.vars.insert(var.0, Var::Lazy(Lazy { slot, make, of }));
        Ok(true)
    }

    /// `*x`
    pub fn lazy_value(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if name != "Deref::deref" && name != "LazyCell::force" {
            return Ok(None);
        }
        let (ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. }) =
            self.thir[self.referent(args[0])].kind
        else {
            return Ok(None);
        };
        let Some(Var::Lazy(Lazy { slot, make, of })) = self.vars.get(&id.0).cloned() else { return Ok(None) };
        let outer = std::mem::replace(&mut self.in_lazy, self.tr.refers(of));
        let made = self.buffer(|cx| cx.apply(&make, Vec::new(), span));
        self.in_lazy = outer;
        let (mut lines, value) = made?;
        lines.push(format!("{slot} = .Some({})", self.passed(&value, of)));
        self.push(format!("if {slot} is .None {}", braces(&lines)));
        let lent = Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, of);
        let shown = self.tr.ty(if self.tr.is_copy(of) { of } else { lent }, span)?;
        let text = format!("match {slot} {{\n.Some(v) => v\n.None => rs.panic<{shown}>(\"unreachable\")\n}}");
        let known = self.temp("known", &shown, &text);
        self.items.insert(known.clone());
        Ok(Some(known))
    }
}
