//! `parts: Vec<Vec<&T>>` as a parameter whose lists the function only goes over. Blood ties the
//! views in a list that it is given to that list, so none of them could leave the function. Those
//! in a list that it is lent can, and Rust can't tell the difference: the lists are gone after the call.
use crate::exprs::{Cx, Var};
use crate::iters::{Pipe, Src, Stage};
use crate::models::generic_first;
use crate::tr::Tr;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::BorrowKind;
use rustc_middle::thir::{ExprId, ExprKind, PatKind, Thir};
use rustc_middle::ty::{self, Ty};

/// The expression behind scopes and uses.
fn bare(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    while let ExprKind::Scope { value: of, .. } = thir[e].kind {
        e = of;
    }
    e
}

impl<'tcx> Tr<'tcx> {
    fn is_list_of_lists(&self, t: Ty<'tcx>) -> bool {
        let list = |t: Ty<'tcx>| self.adt_is(t, "Vec").then(|| generic_first(t));
        list(t).and_then(list).is_some_and(|item| self.is_copy(item) && self.refers(item))
    }

    pub fn is_lent_list(&self, def: DefId, sig: &ty::FnSig<'tcx>, i: usize) -> bool {
        let lent = |def: DefId, i: usize| {
            matches!(self.path(def).as_str(), "bald_par::Par::into_iter" | "std::iter::IntoIterator::into_iter")
                || def.is_local() && i < sig.inputs().len() && self.only_goes_over(def, i)
        };
        self.is_list_of_lists(sig.inputs()[i]) && self.refers(sig.output()) && !self.recurs(def) && lent(def, i)
    }

    /// Whether a function does no more with a parameter than to look at it, to go over it, or to
    /// hand it on to one like that.
    fn only_goes_over(&self, def: DefId, i: usize) -> bool {
        let Some((thir, _)) = def.as_local().and_then(|def| self.tcx.thir_body(def).ok()) else { return false };
        let thir = thir.borrow();
        let Some(PatKind::Binding { var, mode, subpattern: None, .. }) =
            thir.params.iter().nth(i).and_then(|p| p.pat.as_ref()).map(|p| &p.kind)
        else {
            return false;
        };
        let is = |e: ExprId| matches!(thir[bare(&thir, e)].kind, ExprKind::VarRef { id } if id.0 == var.0);
        let mut good = 0;
        for e in &thir.exprs {
            match &e.kind {
                ExprKind::Borrow { arg, borrow_kind: BorrowKind::Shared } => good += usize::from(is(*arg)),
                ExprKind::Call { ty, args, .. } => {
                    let ty::FnDef(called, _) = ty.kind() else { continue };
                    let goes_over = |at: usize| match self.path(*called).as_str() {
                        "bald_par::Par::into_iter" | "std::iter::IntoIterator::into_iter" => true,
                        _ => called.is_local() && !self.recurs(*called) && self.only_goes_over(*called, at),
                    };
                    good += args.iter().enumerate().filter(|(at, a)| is(**a) && goes_over(*at)).count();
                }
                _ => {}
            }
        }
        let all = thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::VarRef { id } if id.0 == var.0)).count();
        mode.1.is_not() && good == all
    }
}

impl<'tcx> Tr<'tcx> {
    /// Whether a function is given a struct with views and other things in it, and returns a list of views.
    /// Blood ties the views in a parameter that is given away to the parameter.
    fn lists_given(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        let parts = |t: Ty<'tcx>| {
            let ty::Adt(of, args) = t.kind() else { return Vec::new() };
            if !of.did().is_local() {
                return Vec::new();
            }
            of.all_fields().map(|f| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args))).collect()
        };
        let given = |t: Ty<'tcx>| {
            t.is_adt() && !self.is_copy(t) && {
                let parts = parts(t);
                parts.iter().any(|&t| t.is_ref()) && !parts.iter().all(|&t| self.is_copy(t))
            }
        };
        let lists = |t: Ty<'tcx>| self.adt_is(t, "Vec") && self.refers(generic_first(t));
        let made = |t: Ty<'tcx>| t.walk().filter_map(|a| a.as_type()).any(|t| parts(t).into_iter().any(lists));
        made(sig.output())
            && sig.inputs().iter().any(|&t| t != sig.output() && given(t))
            && !self.recurs(def)
            && def.is_local()
    }

    /// Whether a function gives `&[]` or a part of what it is lent, and has another argument that it only
    /// looks at, as `fn bytes<'a>(data: &'a [u8], section: &Section) -> &'a [u8]`. Blood ties the result to both.
    fn picks_a_part(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        let output = sig.output();
        if !output.is_ref() || output.peel_refs().builtin_index() != Some(self.tcx.types.u8) || self.recurs(def) {
            return false;
        }
        let looks = |i: usize| sig.inputs()[i].peel_refs().is_adt() && self.only_looked_at(def, i);
        let Some((thir, _)) = def.as_local().and_then(|def| self.tcx.thir_body(def).ok()) else { return false };
        let thir = thir.borrow();
        (0..sig.inputs().len()).any(looks)
            && thir.exprs.iter().any(|e| matches!(&e.kind, ExprKind::Array { fields } if fields.is_empty()))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether to write such a function out: where the result may leave this function, and what was looked
    /// at may not.
    pub fn picks_apart(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        self.output().is_some_and(|t| !t.is_ref() && self.tr.refers(t)) && self.tr.picks_a_part(def, sig)
            || self.tr.lists_given(def, sig)
    }

    /// The items of such a parameter, each a copy of its list.
    pub fn lent_list_pipe(&self, e: ExprId) -> Option<Pipe<'tcx>> {
        let ExprKind::VarRef { id } = &self.thir[self.peel(e)].kind else { return None };
        let Some(Var::Text(name)) = self.vars.get(&id.0) else { return None };
        let t = self.et(e);
        if !self.fixed.contains(name) || !self.tr.is_list_of_lists(t) {
            return None;
        }
        let tcx = self.tr.tcx;
        let item = generic_first(t);
        let src = Src::Slice { base: name.clone(), lo: String::new(), hi: String::new(), back: false };
        let from = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, item);
        Some(Pipe { src, stages: vec![Stage::Cloned], item, from, live: false })
    }
}
