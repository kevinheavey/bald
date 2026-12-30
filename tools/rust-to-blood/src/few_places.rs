//! A `for` loop over a few places that are named: `for x in [&mut a, &mut b].into_iter().chain(..)`.
//!
//! Blood has no list of places, so the body is written once for each.
use crate::exprs::{Cx, Target};
use crate::once::is_plain;
use crate::tr::{R, no};
use rustc_middle::thir::{ExprId, ExprKind, Pat};
use rustc_middle::ty;

impl<'tcx> Cx<'_, 'tcx> {
    /// Emit the turns of the named places. What is left to iterate over is returned.
    pub fn few_places(&mut self, from: ExprId, pat: &Pat<'tcx>, body: ExprId, scopes: &[Target]) -> R<Option<ExprId>> {
        let (first, rest) = match self.lookup_call(from) {
            Some((name, args)) if name == "Iterator::chain" => (args[0], Some(args[1])),
            _ => (from, None),
        };
        let first = match self.lookup_call(first) {
            Some((name, args)) if name == "IntoIterator::into_iter" => args[0],
            _ => first,
        };
        let fields = match &self.thir[self.peel(first)].kind {
            ExprKind::Array { fields } => fields.clone(),
            _ => return Ok(Some(from)),
        };
        if self.et(first).builtin_index().is_none_or(|t| t.ref_mutability() != Some(ty::Mutability::Mut)) {
            return Ok(Some(from));
        }
        let within = self.thir[body].span;
        let jumps = self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Break { label, .. } | ExprKind::Continue { label } => {
                scopes.contains(&Target::Scope(*label)) && within.contains(e.span)
            }
            _ => false,
        });
        if jumps {
            return no(self.span(from), "leaving a loop over a few `&mut` early");
        }
        let places = fields.iter().map(|&f| self.mut_place(f)).collect::<R<Vec<_>>>()?;
        for (&field, place) in fields.iter().zip(&places) {
            if !is_plain(place.trim_start_matches("mut ")) {
                return no(self.span(field), "a loop over a few `&mut` that are not variables or fields");
            }
        }
        let vars = self.vars.clone();
        for (&field, place) in fields.iter().zip(&places) {
            self.bind(pat, place, self.et(field))?;
            let lines = self.body(body, true)?;
            self.out.extend(lines);
            self.vars = vars.clone();
        }
        Ok(rest)
    }
}
