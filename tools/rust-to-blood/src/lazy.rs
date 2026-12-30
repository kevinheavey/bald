//! A `LazyCell` in a variable: an `Option` that is empty until the value is
//! first asked for, with the closure written out at each place that asks.
//!
//! The value of a lazy `static` is worked out where it is used.
use crate::exprs::{Clo, Cx, Var, braces};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

#[derive(Clone)]
pub struct Lazy<'tcx> {
    slot: String,
    make: Clo<'tcx>,
    of: Ty<'tcx>,
}

impl<'tcx> Tr<'tcx> {
    /// The value of a `Lazy` or a reference to one.
    pub fn lazy_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match t.peel_refs().kind() {
            ty::Adt(def, args) if matches!(self.path(def.did()).as_str(), "std::sync::LazyLock" | "bald_par::Lazy") => {
                Some(args.type_at(0))
            }
            _ => None,
        }
    }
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

    /// The value of `static X: Lazy<T> = Lazy::new(f);`, worked out at each use. `f` does nothing but give
    /// a value, so it is the same one each time, and `T` shows no change and no end.
    pub fn lazy_static(&mut self, of: ExprId, span: Span) -> R<Option<String>> {
        let referent = self.referent(of);
        let ExprKind::StaticRef { def_id, .. } = self.thir[referent].kind else {
            // The address of the static.
            return Ok(None);
        };
        let t = self.et(of).peel_refs();
        let (Some(t), Some(id)) = (self.tr.lazy_of(t), def_id.as_local()) else { return Ok(None) };
        let (thir, body) = crate::exprs::thir_of(self.tr, id)?;
        let make = self.inside(thir, ty::List::empty(), Default::default(), |cx| {
            let body = cx.peel(body);
            match &cx.thir[body].kind {
                ExprKind::Call { args, .. } if args.len() == 1 => cx.closure_of(args[0]),
                _ => no(span, "a static that is lazy in another way"),
            }
        })?;
        if self.closure_acts(&make) || self.tr.holds_cell(t, &mut Default::default()) {
            return no(span, "a lazy static whose function does more than give a value");
        }
        if self.tr.dropped(t) != Dropped::Never {
            return no(span, "a lazy static whose value must be dropped");
        }
        if !self.written_out() && !self.tr.is_copy(t) && self.output().is_some_and(|output| self.tr.refers(output)) {
            return no(span, "a reference into a lazy static that the function may return");
        }
        let shown = self.tr.ty(t, span)?;
        let value = self.apply(&make, Vec::new(), span)?;
        Ok(Some(self.temp("known", &shown, &value)))
    }

    /// `*x`
    pub fn lazy_value(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if !["Deref::deref", "LazyCell::force", "LazyLock::force", "Lazy::force"].contains(&name) {
            return Ok(None);
        }
        if let Some(value) = self.lazy_static(args[0], span)? {
            return Ok(Some(value));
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
