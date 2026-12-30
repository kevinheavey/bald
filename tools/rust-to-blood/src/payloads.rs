//! `option.as_mut()` and `option.as_mut().map(|x| &mut x.field)` as an argument `Option<&mut T>`.
//!
//! Blood lends no part of what an `Option` has, so the value is taken out for the call, and is
//! put back before anything looks at what the call gave.
use crate::exprs::Cx;
use crate::host::Dropped;
use crate::models::generic_first;
use crate::tr::{R, no};
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::Ty;
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// The place of the `Option` in `option.as_mut()`, and what `map` picks in its value.
    fn payload_of(&self, e: ExprId) -> Option<(ExprId, Option<ExprId>)> {
        self.tr.perhaps(self.et(e))?;
        let e = self.peel(e);
        if let ExprKind::VarRef { id } = &self.thir[e].kind {
            return self.payloads.get(&id.0).and_then(|&init| self.payload_of(init));
        }
        let (name, args) = self.lookup_call(e)?;
        let (lent, pick) = match name.as_str() {
            "Option::map" => (args[0], Some(args[1])),
            _ => (e, None),
        };
        let place = self.borrowed_arg(self.as_mut_arg(lent)?);
        (self.tr.adt_is(self.et(place), "Option") && self.is_field_path(place)).then_some((place, pick))
    }

    /// Whether a place is a field of a variable that always refers to the same.
    pub fn is_field_path(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::VarRef { id } => {
                !self.is_mutable(id.0) || self.et(e).ref_mutability().is_none() && !self.et(e).is_ref()
            }
            // Another reference may be put there.
            ExprKind::Deref { arg }
                if self.et(*arg).is_ref() && matches!(self.thir[self.peel(*arg)].kind, ExprKind::Field { .. }) =>
            {
                false
            }
            ExprKind::Field { lhs: of, .. } | ExprKind::Deref { arg: of } | ExprKind::Borrow { arg: of, .. } => {
                self.is_field_path(*of)
            }
            _ => false,
        }
    }

    /// `let x = option.as_mut();`, where only one call takes `x`: the borrow keeps the `Option` as it is until then.
    pub fn bind_payload(&mut self, pat: &Pat<'tcx>, init: ExprId) -> bool {
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else { return false };
        let var: HirId = var.0;
        if self.payload_of(init).is_none() || self.is_mutable(var) {
            return false;
        }
        let named = |e: ExprId| matches!(&self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var);
        let uses = self.thir.exprs.indices().filter(|&e| named(e)).count();
        let given = self
            .thir
            .exprs
            .iter()
            .any(|x| matches!(&x.kind, ExprKind::Call { args, .. } if args.iter().any(|&a| named(self.peel(a)))));
        if uses == 1 && given {
            self.payloads.insert(var, init);
        }
        uses == 1 && given
    }

    /// Take out the value for an argument: whether there is one, and the place that is lent.
    pub fn take_payload(&mut self, e: ExprId, span: Span) -> R<Option<(String, String)>> {
        let Some((option, pick)) = self.payload_of(e).filter(|_| self.takes_payloads) else { return Ok(None) };
        let of = generic_first(self.et(option));
        if self.tr.refers(of) || self.tr.dropped(of) != Dropped::Never || self.tr.carries(of) {
            return no(span, format!("a `&mut` to what may be in a `{}`", self.et(option)));
        }
        let place = self.mut_place(option)?;
        let place = self.settled_place(&place)?;
        let shown = self.tr.ty(of, span)?;
        let whole = self.temp("whole", &format!("Option<{shown}>"), &format!("std.mem.replace(mut {place}, .None)"));
        let there = self.temp("there", "bool", &format!("{whole} is .Some(_)"));
        let (mut lines, empty) = self.buffer(|cx| cx.default_of(of, span))?;
        lines.push(empty);
        let v = self.fresh("v");
        let none = crate::exprs::braces(&lines);
        let text = format!("match move {whole} {{\n.Some({v}) => {}\n.None => {none}\n}}", self.passed(&v, of));
        let lent = self.temp("lent", &shown, &text);
        let back = self.passed(&lent, of);
        self.keep_lent(format!("if {there} {{ {place} = .Some({back}) }}"));
        let Some(pick) = pick else { return Ok(Some((there, lent))) };
        let clo = self.closure_of(pick)?;
        let t = Ty::new_mut_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, of);
        let before = self.out.len();
        let part = self.apply_with(&clo, vec![(lent.clone(), t)], span, |cx, body| cx.mut_place(body))?;
        // The closure runs without a value, too.
        let unboxed = |l: &String| l.starts_with("let ") && l.contains(" = std.Box.take(mut ") && !l.contains('\n');
        if !self.out[before..].iter().all(unboxed) || part.contains(['(', '[']) {
            return no(self.span(pick), "a closure that does more than name a field of what may be missing");
        }
        Ok(Some((there, part)))
    }

    /// Translate a call that is given such arguments, or can't be.
    pub fn with_payloads(
        &mut self,
        e: ExprId,
        args: &[ExprId],
        call: impl FnOnce(&mut Self) -> R<String>,
    ) -> R<String> {
        let takes = args.iter().any(|&a| self.payload_of(a).is_some());
        let outer = std::mem::replace(&mut self.takes_payloads, takes);
        let (open, held) = (self.refills.len(), self.held.len());
        let done = call(self);
        self.takes_payloads = outer;
        let text = done?;
        if !takes || self.refills.len() == open {
            return Ok(text);
        }
        if self.tr.refers(self.et(e)) || self.drops {
            return no(self.span(e), "a call that refers to what may be in an `Option`");
        }
        if self.et(e).is_unit() {
            self.push(text);
            return self.close(open, held, None).map(|_| "()".to_owned());
        }
        Ok(self.close(open, held, Some((text, e)))?.unwrap())
    }
}
