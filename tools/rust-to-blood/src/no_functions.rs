//! `let image = Image::parse(bytes)?`, for a struct with an `Option` of a function in it, where all that
//! `parse` ever puts there is `None`. So the variable has no function until one is assigned.
use crate::exprs::Cx;
use crate::tr::{R, Tr};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{AdtExprBase, ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

impl<'tcx> Tr<'tcx> {
    fn has_functions(&self, t: Ty<'tcx>) -> bool {
        self.is_function_ref(t) || !self.function_places(t).is_empty()
    }

    /// Whether a value of this type could hold a function, however deep.
    fn may_have_functions(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        t.walk().filter_map(|part| part.as_type()).any(|t| {
            if matches!(t.kind(), ty::Param(_) | ty::Alias(..) | ty::Dynamic(..)) || self.has_functions(t) {
                return true;
            }
            let ty::Adt(def, args) = t.kind() else { return false };
            def.did().is_local()
                && seen.insert(t)
                && def.all_fields().any(|f| {
                    let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.may_have_functions(of, seen)
                })
        })
    }

    /// Whether every struct that a function of the crate gives has `None` for each function in it.
    fn gives_no_function(&self, def: DefId, seen: &mut HashSet<DefId>) -> bool {
        let Some(id) = def.as_local() else { return false };
        if !seen.insert(def) {
            return true;
        }
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        let sig = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
        // A closure can only be called: what it gives is looked at there.
        let called = |t: Ty<'tcx>| {
            matches!(t.kind(), ty::Param(_))
                && self.tcx.param_env(def).caller_bounds().any(|p| {
                    p.as_trait_clause()
                        .is_some_and(|p| p.self_ty().skip_binder() == t && self.tcx.is_fn_trait(p.def_id()))
                })
        };
        if sig.inputs().iter().any(|&t| !called(t) && self.may_have_functions(t, &mut HashSet::new())) {
            return false;
        }
        let mut bodies = vec![id];
        while let Some(id) = bodies.pop() {
            let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
            let thir = thir.borrow();
            for e in &thir.exprs {
                if let ExprKind::Closure(of) = &e.kind {
                    bodies.push(of.closure_id);
                }
                if !self.puts_no_function(def, &thir, &e.kind, e.ty, seen) {
                    return false;
                }
            }
        }
        true
    }

    fn puts_no_function(
        &self,
        owner: DefId,
        thir: &Thir<'tcx>,
        e: &ExprKind<'tcx>,
        t: Ty<'tcx>,
        seen: &mut HashSet<DefId>,
    ) -> bool {
        match e {
            ExprKind::Adt(adt) => {
                let none = |e: ExprId| {
                    let mut e = e;
                    while let ExprKind::Scope { value, .. } = &thir[e].kind {
                        e = *value;
                    }
                    matches!(&thir[e].kind, ExprKind::Adt(adt) if adt.fields.is_empty())
                };
                let function =
                    |e: ExprId| self.is_function_ref(thir[e].ty) || self.maybe_signature(thir[e].ty).is_some();
                self.maybe_signature(t).is_some()
                    || adt.fields.iter().all(|f| !function(f.expr) || none(f.expr))
                        && !matches!(adt.base, AdtExprBase::DefaultFields(_))
            }
            ExprKind::Call { ty, args, .. } => {
                let lent = |t: Ty<'tcx>| crate::pats::is_mut_ref(t) && self.has_functions(t.peel_refs());
                if args.iter().any(|&a| lent(thir[a].ty)) {
                    return false;
                }
                match ty.kind() {
                    _ if !self.has_functions(t) => true,
                    ty::FnDef(def, _) if def.is_local() && !self.tcx.is_constructor(*def) => {
                        self.tcx.trait_of_assoc(*def).is_none() && self.gives_no_function(*def, seen)
                    }
                    ty::FnDef(def, _) if self.tcx.is_constructor(*def) => true,
                    // It gives what it is given, which is made here too.
                    ty::FnDef(def, args) => {
                        let env = ty::TypingEnv::post_analysis(self.tcx, owner);
                        let found = ty::Instance::try_resolve(self.tcx, env, *def, args.skip_binder());
                        found.is_ok_and(|f| f.is_some_and(|f| !f.def_id().is_local()))
                    }
                    _ => false,
                }
            }
            ExprKind::Assign { lhs, .. } => self.maybe_signature(thir[*lhs].ty).is_none(),
            ExprKind::NamedConst { .. } | ExprKind::StaticRef { .. } => !self.has_functions(t),
            _ => true,
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The call that makes what `call?`, `call.unwrap()` and the like give.
    fn made_by(&self, e: ExprId) -> Option<DefId> {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } => {
                let ExprKind::Call { args, .. } = &self.thir[self.peel(*scrutinee)].kind else { return None };
                self.made_by(args[0])
            }
            ExprKind::Call { ty, args, .. } => {
                let ty::FnDef(def, _) = *ty.kind() else { return None };
                if def.is_local() {
                    return Some(def);
                }
                let (name, _) = self.lookup_call(e)?;
                let same = ["Option::unwrap", "Option::expect", "Result::unwrap", "Result::expect", "Result::ok"]
                    .contains(&name.as_str())
                    || ["Result::map_err", "Option::ok_or", "Option::ok_or_else"].contains(&name.as_str())
                    || ["Context::context", "Context::with_context"].contains(&name.as_str());
                same.then(|| self.made_by(args[0]))?
            }
            _ => None,
        }
    }

    /// The argument `text`, in a variable that is known to have no function if what makes it gives none.
    pub fn without_functions(&mut self, e: ExprId, text: String, t: Ty<'tcx>, span: Span) -> R<String> {
        if !t.is_ref() || self.is_path(&text) || self.tr.function_places(t).is_empty() {
            return Ok(text);
        }
        let of = self.borrowed_arg(e);
        let Some(def) = self.made_by(of) else { return Ok(text) };
        let whole = self.et(of);
        if whole.is_ref()
            || self.tr.dropped(whole) != crate::host::Dropped::Never
            || !self.tr.gives_no_function(def, &mut HashSet::new())
        {
            return Ok(text);
        }
        let shown = self.tr.ty(whole, span)?;
        let name = self.temp("made", &shown, &text);
        self.note_no_functions(of, &name, whole, span)?;
        Ok(name)
    }

    /// Note that the new variable `name` has no function, if what makes its value never gives one.
    pub fn note_no_functions(&mut self, init: ExprId, name: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        let places = self.tr.function_places(t);
        if t.is_ref() || places.iter().all(|(part, _)| self.function_at(&format!("{name}{part}")).is_some()) {
            return Ok(());
        }
        let Some(def) = self.made_by(init) else { return Ok(()) };
        if !self.tr.gives_no_function(def, &mut HashSet::new()) {
            return Ok(());
        }
        for (part, sig) in places {
            let clo = self.missing_function(sig, span)?;
            self.functions.insert(format!("{name}{part}"), clo);
        }
        Ok(())
    }
}
