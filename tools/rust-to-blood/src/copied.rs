//! What Rust copies out of a place that then changes, where Blood would go on to look at the place.

use rustc_hir::HirId;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::hir::place::ProjectionKind;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};

use crate::effects::{paths, within};
use crate::exprs::{Cx, Var};
use crate::tr::{R, no};

impl<'tcx> Cx<'_, 'tcx> {
    /// Blood lends a function every struct, list and tuple. One that Rust copies is copied here if another
    /// argument is lent the place that it is in, or changes it.
    pub fn copied_beside(&mut self, es: &[ExprId], texts: &mut [String], inputs: &[Ty<'tcx>]) {
        let place = |cx: &Self, text: &str| {
            cx.is_path(text) || text.ends_with(']') && text.split_once('[').is_some_and(|(of, _)| cx.is_path(of))
        };
        for i in 0..texts.len() {
            let t = inputs[i];
            let single = t.is_primitive() || t.is_ref() || t.is_raw_ptr() || self.tr.is_callable(t);
            if single || !self.tr.is_copy(t) || !place(self, &texts[i]) {
                continue;
            }
            let names = |text: &str| -> Vec<String> {
                text.split(|c: char| !c.is_alphanumeric() && c != '_').map(str::to_owned).collect()
            };
            let root = names(&texts[i]).swap_remove(0);
            let changed = (0..texts.len()).any(|j| {
                let lent = texts[j].starts_with("mut ")
                    || inputs[j].ref_mutability() == Some(ty::Mutability::Mut)
                    || self.tr.is_callable(inputs[j]);
                j != i && (lent || j > i && self.acts_in(es[j], &texts[j])) && names(&texts[j]).contains(&root)
            });
            if changed {
                texts[i] = self.copy_of(&texts[i]);
            }
        }
    }

    /// The place of a list that an iterator takes by value, or a variable for the list if this function
    /// changes the place after that.
    pub fn taken_list(&mut self, e: ExprId) -> R<String> {
        let place = self.steady(e)?;
        if !self.is_place(self.peel(e)) || !self.changes_later(e, &place) {
            return Ok(place);
        }
        let t = self.et(e);
        let shown = self.tr.ty(t, self.span(e))?;
        let value = self.passed(&place, t);
        Ok(self.temp("items", &shown, &value))
    }

    pub fn changes_later(&mut self, e: ExprId, place: &str) -> bool {
        let place = paths(place).next().unwrap_or_default().to_owned();
        let (root, taken) = (crate::order::root(&self.thir, e), self.span(e).source_callsite());
        let thir = self.thir.clone();
        thir.exprs.iter().any(|x| {
            let mut changed = match &x.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                ExprKind::Borrow { borrow_kind, arg } if borrow_kind.mutability().is_mut() => *arg,
                _ => return false,
            };
            if x.span.source_callsite().hi() <= taken.hi() {
                return false;
            }
            while let ExprKind::Index { lhs, .. } | ExprKind::Field { lhs, .. } = thir[self.peel(changed)].kind
                && self.path_of(changed).is_none()
            {
                changed = lhs;
            }
            match self.path_of(changed) {
                Some(path) => within(&place, &path),
                None => root.is_some() && crate::order::root(&thir, changed) == root,
            }
        })
    }

    /// `&mut { x }` lends a copy.
    pub fn lent_block(&mut self, e: ExprId) -> R<Option<String>> {
        let mut at = e;
        loop {
            at = match self.thir[at].kind {
                ExprKind::Scope { value, .. } => value,
                ExprKind::PlaceTypeAscription { source, .. } | ExprKind::ValueTypeAscription { source, .. } => source,
                ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => lhs,
                ExprKind::Block { .. } => break,
                _ => return Ok(None),
            };
        }
        let of = self.peel(at);
        if !self.is_place(of) || !self.tr.is_copy(self.et(of)) || self.et(of).is_ref() {
            return Ok(None);
        }
        let span = self.span(e);
        if !matches!(self.thir[self.scoped(e)].kind, ExprKind::Block { .. }) {
            return no(span, "a `&mut` to a part of a block's value");
        }
        let value = self.val(of)?;
        let shown = self.tr.ty(self.et(of), span)?;
        Ok(Some(self.temp("lent", &shown, &value)))
    }

    fn scoped(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Scope { value, .. } = self.thir[e].kind {
            e = value;
        }
        e
    }

    /// Whether a closure changes a variable that it captures.
    pub fn closure_changes(&self, closure: LocalDefId, var: HirId) -> bool {
        let Ok((thir, _)) = self.tr.tcx.thir_body(closure) else { return true };
        let thir = thir.borrow();
        thir.exprs.iter().any(|x| {
            let changed = match &x.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                ExprKind::Borrow { borrow_kind, arg } if borrow_kind.mutability().is_mut() => *arg,
                _ => return false,
            };
            crate::order::root(&thir, changed) == Some(var)
        })
    }

    /// A closure borrows from what a reference refers to when it is made: `let f = || q.len(); q = other; f()`.
    pub fn seen_through(
        &mut self,
        capture: &ty::CapturedPlace<'tcx>,
        upvar: ExprId,
        closure: ExprId,
    ) -> R<Option<String>> {
        let place = &capture.place;
        let shared = |i: usize| place.ty_before_projection(i).ref_mutability() == Some(ty::Mutability::Not);
        let derefs = |i: &usize| matches!(place.projections[*i].kind, ProjectionKind::Deref);
        let Some(at) = (0..place.projections.len()).filter(derefs).find(|&i| shared(i)) else { return Ok(None) };
        let var = capture.get_root_variable();
        if !capture.is_by_ref() || !self.assigned_after(var, closure, true) || !self.sees_changes(closure, var) {
            return Ok(None);
        }
        let span = self.span(closure);
        let Some(Var::Text(text)) = self.vars.get(&var).cloned().filter(|_| at == 0) else {
            // The place of the reference itself.
            let mut part = self.borrowed_arg(upvar);
            for _ in at..place.projections.len() {
                part = match self.thir[self.peel(part)].kind {
                    ExprKind::Field { lhs: of, .. } | ExprKind::Deref { arg: of } => of,
                    _ => part,
                };
            }
            let part = self.path_of(part);
            if part.is_some_and(|part| !self.changes_later(closure, &part)) {
                return Ok(None);
            }
            return no(span, "a closure that borrows through a reference that changes afterwards");
        };
        let shown = self.tr.ty(self.mono(place.base_ty), span)?;
        Ok(Some(self.temp("kept", &shown, &text)))
    }

    /// Whether a closure may still be there when a variable changes: it is in a variable, or the call
    /// that it is for changes that one too.
    fn sees_changes(&self, closure: ExprId, var: HirId) -> bool {
        let ExprKind::Closure(made) = &self.thir[self.peel(closure)].kind else { return true };
        let def = made.closure_id.to_def_id();
        let has = |t: Ty<'tcx>| {
            t.walk().any(|part| matches!(part.as_type().map(|t| t.kind()), Some(ty::Closure(of, _)) if *of == def))
        };
        let kept = self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => has(e.ty),
            ExprKind::PointerCoercion { source, .. } => has(self.thir[*source].ty),
            _ => false,
        });
        let at = self.span(closure).source_callsite();
        let around = self.thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. }) && !has(e.ty));
        let user = around.map(|e| e.span.source_callsite()).filter(|s| s.contains(at)).min_by_key(|s| s.hi() - s.lo());
        let Some(user) = user.filter(|_| !kept) else { return true };
        self.thir.exprs.iter().any(|e| {
            let place = match e.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => lhs,
                ExprKind::Borrow { borrow_kind, arg } if borrow_kind.mutability().is_mut() => arg,
                _ => return false,
            };
            user.contains(e.span.source_callsite()) && crate::order::root(&self.thir, place) == Some(var)
        })
    }
}
