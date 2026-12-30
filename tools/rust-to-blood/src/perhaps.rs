//! `Option<&mut T>` as a value: a `bool` that says whether the reference is
//! there, with the place it refers to beside it, as for a struct with a `&mut`
//! field. A function takes the place as a `mut` parameter of its own, and gets
//! an empty value for it if there is none.
use crate::exprs::{Cx, Var, braces, is_name};
use crate::models::generic_first;
use crate::pats::is_mut_ref;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::{self, Ty};

impl<'tcx> Tr<'tcx> {
    /// The `T` of an `Option<&mut T>`.
    pub fn perhaps(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let of = generic_first(t);
        let to = of.builtin_deref(true).filter(|_| self.adt_is(t, "Option") && is_mut_ref(of))?;
        let plain = !to.is_ref() && to.is_sized(self.tcx, self.env()) && !self.is_iterator(to) && !self.is_callable(to);
        plain.then_some(to)
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The variable of type `Option<&mut T>` that `e` lends or copies.
    fn perhaps_var(&self, e: ExprId) -> Option<String> {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. }
                if self.tr.perhaps(self.et(e)).is_some() =>
            {
                match self.vars.get(&id.0) {
                    Some(Var::Text(name)) => self.lent_perhaps(name).map(|_| name.clone()),
                    _ => None,
                }
            }
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.perhaps_var(*arg),
            ExprKind::Field { lhs, name, .. } if self.tr.is_perhaps_field(self.et(*lhs), name.as_usize()) => {
                let mut of = self.peel(*lhs);
                while let ExprKind::Deref { arg } = self.thir[of].kind {
                    of = self.peel(arg);
                }
                let (ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. }) = &self.thir[of].kind else {
                    return None;
                };
                let Some(Var::Text(base)) = self.vars.get(&id.0) else { return None };
                let ty::Adt(def, _) = self.et(*lhs).kind() else { return None };
                let name = format!("{base}.{}", crate::tr::field_name(&def.non_enum_variant().fields[*name]));
                self.lent_perhaps(&name).map(|_| name)
            }
            _ => {
                let (name, args) = self.lookup_call(e)?;
                let same = matches!(name.as_str(), "Option::as_deref_mut" | "Option::as_mut" | "Option::as_ref")
                    || name == "Option::as_deref" && self.et(e) == self.et(args[0]).peel_refs();
                same.then(|| self.perhaps_var(args[0])).flatten()
            }
        }
    }

    /// Whether there is a reference, and its place, for what a variable holds.
    pub fn perhaps_found(&self, e: ExprId) -> Option<(String, String)> {
        let name = self.perhaps_var(e)?;
        let place = self.lent_perhaps(&name)?;
        Some((name, place))
    }

    /// Make a variable for an `Option<&mut T>`.
    pub fn perhaps_value(&mut self, e: ExprId, hint: &str) -> R<Option<String>> {
        let Some(of) = self.tr.perhaps(self.et(e)) else { return Ok(None) };
        let span = self.span(e);
        if let Some(name) = self.perhaps_var(e) {
            if !is_name(&name)
                && let Some(place) = self.lent_perhaps(&name)
            {
                let there = self.temp(hint, "bool", &name);
                self.fixed.insert(there.clone());
                self.lend_perhaps(&there, self.et(e), place);
                return Ok(Some(there));
            }
            return Ok(Some(name));
        }
        if let Some((there, place)) = self.take_payload(e, span)? {
            self.fixed.insert(there.clone());
            self.lend_perhaps(&there, self.et(e), place);
            return Ok(Some(there));
        }
        let open = self.refills.len();
        let Some((there, place)) = self.perhaps_made(e)? else { return Ok(None) };
        if self.refills.len() != open {
            return no(span, "an `Option<&mut T>` of a value that is taken out");
        }
        let there = self.temp(hint, "bool", &there);
        let place = match place {
            Some(place) => place,
            None => {
                let shown = self.tr.ty(of, span)?;
                let empty = self.default_of(of, span)?;
                self.temp("nothing", &shown, &empty)
            }
        };
        self.fixed.insert(there.clone());
        self.lend_perhaps(&there, self.et(e), place);
        Ok(Some(there))
    }

    fn perhaps_made(&mut self, e: ExprId) -> R<Option<(String, Option<String>)>> {
        let e = self.peel(e);
        if let ExprKind::Adt(adt) = &self.thir[e].kind {
            let Some(field) = adt.fields.first() else { return Ok(Some(("false".into(), None))) };
            let place = self.lent_item(field.expr)?;
            return Ok(Some(("true".into(), Some(self.settled_place(&place)?))));
        }
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[e].kind else { return Ok(None) };
        let ty::FnDef(def, _) = *self.et(*fun).kind() else { return Ok(None) };
        if self.tr.tcx.is_constructor(def) {
            let place = self.lent_item(args[0])?;
            return Ok(Some(("true".into(), Some(self.settled_place(&place)?))));
        }
        if self.lookup_call(e).is_some_and(|(name, _)| name == "bool::then_some") {
            let there = self.val(args[0])?;
            let there = self.temp("there", "bool", &there);
            let place = self.lent_item(args[1])?;
            return Ok(Some((there, Some(self.settled_place(&place)?))));
        }
        if self.lookup_call(e).is_some_and(|(name, _)| name == "Option::filter")
            && let Some(found) = self.perhaps_value(args[0], "found")?
            && let Some(place) = self.lent_perhaps(&found)
        {
            let span = self.span(e);
            let clo = self.closure_of(args[1])?;
            let of = self.closure_sig(&clo, span)?.0[0];
            let (mut lines, kept) = self.buffer(|cx| cx.apply(&clo, vec![(place.clone(), of)], span))?;
            lines.push(kept);
            return Ok(Some((format!("if {found} {} else {{ false }}", braces(&lines)), Some(place))));
        }
        Ok(None)
    }

    /// `let x = Some(&mut y);`, or a parameter of a function that is written out.
    pub fn bind_perhaps(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Binding { name, var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let Some(value) = self.perhaps_value(init, name.as_str())? else { return Ok(false) };
        if !is_name(&value) {
            return Ok(false);
        }
        self.vars.insert(var.0, Var::Text(value));
        Ok(true)
    }
}
