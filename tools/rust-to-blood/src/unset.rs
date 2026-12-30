//! Statics with a cell that is filled once, and that nothing in the package can fill.
//!
//! Blood's statics can't hold a cell. If no function that this crate leads to does more with one
//! than to ask for its value, it stays empty, and an empty cell where it is read is the same.
use crate::closed_locks::ONCE;
use crate::exprs::Cx;
use crate::tr::{R, Tr};
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};

/// What the bodies of this crate and its dependencies mention.
#[derive(Default)]
pub struct Mentions {
    /// The functions, constants and statics in the bodies that can run.
    reached: HashSet<DefId>,
    /// The bodies that do more with a static than to read its cell.
    used: HashMap<DefId, Vec<DefId>>,
}

impl<'tcx> Tr<'tcx> {
    /// Whether this static only has a cell that is filled once, and stays empty.
    fn stays_empty(&mut self, id: LocalDefId, t: Ty<'tcx>) -> bool {
        let cell = matches!(t.kind(), ty::Adt(def, _) if ONCE.contains(&self.path(def.did()).as_str()));
        let Some((thir, body)) = self.tcx.thir_body(id).ok().filter(|_| cell) else { return false };
        if !self.is_empty_in(&thir.borrow(), body, false) {
            return false;
        }
        if self.mentions.is_none() {
            self.mentions = Some(std::rc::Rc::new(self.find_mentions()));
        }
        let known = self.mentions.as_ref().unwrap();
        known.used.get(&id.to_def_id()).is_none_or(|by| by.iter().all(|f| !known.reached.contains(f)))
    }

    /// The static whose cell a call asks for its value.
    fn asked_static(&self, thir: &Thir<'tcx>, e: ExprId) -> Option<ExprId> {
        let ExprKind::Call { fun, args, .. } = &thir[e].kind else { return None };
        let ty::FnDef(def, _) = *thir[*fun].ty.kind() else { return None };
        let owner = self.tcx.inherent_impl_of_assoc(def)?;
        let ty::Adt(owner, _) = self.tcx.type_of(owner).instantiate_identity().skip_norm_wip().kind() else {
            return None;
        };
        if self.tcx.item_name(def).as_str() != "get" || !ONCE.contains(&self.path(owner.did()).as_str()) {
            return None;
        }
        let mut e = args[0];
        loop {
            e = match &thir[e].kind {
                ExprKind::Scope { value, .. } => *value,
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::StaticRef { .. } => return Some(e),
                _ => return None,
            }
        }
    }

    fn find_mentions(&self) -> Mentions {
        let tcx = self.tcx;
        let mut found = Mentions::default();
        let mut calls: HashMap<DefId, Vec<DefId>> = HashMap::new();
        let mut open: Vec<DefId> = Vec::new();
        for id in tcx.hir_body_owners() {
            let of = id.to_def_id();
            let parent = tcx.opt_parent(of);
            // Calls of trait methods and the ends of values don't name the function that runs.
            let hidden =
                parent.is_some_and(|p| matches!(tcx.def_kind(p), DefKind::Impl { of_trait: true } | DefKind::Trait));
            if hidden || !self.is_merged(id) {
                open.push(of);
            }
            let Ok((thir, _)) = tcx.thir_body(id) else { continue };
            let thir = thir.borrow();
            let asked: HashSet<_> = thir.exprs.indices().filter_map(|e| self.asked_static(&thir, e)).collect();
            let names = calls.entry(of).or_default();
            for (e, expr) in thir.exprs.iter_enumerated() {
                // Types name the functions and closures that values are of.
                names.extend(expr.ty.walk().filter_map(|part| match part.as_type()?.kind() {
                    ty::FnDef(def, _) | ty::Closure(def, _) => Some(*def),
                    _ => None,
                }));
                match &expr.kind {
                    ExprKind::Closure(c) => names.push(c.closure_id.to_def_id()),
                    ExprKind::NamedConst { def_id, .. } | ExprKind::ConstBlock { did: def_id, .. } => {
                        names.push(*def_id);
                    }
                    ExprKind::StaticRef { def_id, .. } => {
                        names.push(*def_id);
                        if !asked.contains(&e) {
                            found.used.entry(*def_id).or_default().push(of);
                        }
                    }
                    _ => {}
                }
            }
        }
        open.extend(self.exported());
        while let Some(def) = open.pop() {
            if found.reached.insert(def) {
                open.extend(calls.get(&def).into_iter().flatten());
            }
        }
        found
    }

    /// The functions of dependencies that this crate exports with a `use`, by themselves or in a
    /// module or type.
    fn exported(&self) -> Vec<DefId> {
        let tcx = self.tcx;
        let mut outer: HashSet<DefId> = HashSet::new();
        let modules = tcx.hir_crate_items(()).definitions().filter(|&id| tcx.def_kind(id) == DefKind::Mod);
        for id in modules.chain([rustc_hir::def_id::CRATE_DEF_ID]).filter(|&id| !self.is_merged(id)) {
            for child in tcx.module_children_local(id) {
                if let Res::Def(_, def) = child.res
                    && child.vis.is_public()
                    && !child.reexport_chain.is_empty()
                {
                    outer.insert(def);
                }
            }
        }
        let shows = |id: LocalDefId| {
            let mut at = id.to_def_id();
            loop {
                if outer.contains(&at) {
                    return true;
                }
                let Some(parent) = tcx.opt_parent(at) else { return false };
                at = match tcx.type_of_impl(parent) {
                    Some(of) => of,
                    None => parent,
                };
            }
        };
        tcx.hir_body_owners().filter(|&id| shows(id)).map(|id| id.to_def_id()).collect()
    }
}

trait TypeOfImpl {
    fn type_of_impl(&self, of: DefId) -> Option<DefId>;
}

impl TypeOfImpl for rustc_middle::ty::TyCtxt<'_> {
    /// The type of the crate that an implementation without a trait is for.
    fn type_of_impl(&self, of: DefId) -> Option<DefId> {
        if self.def_kind(of) != (DefKind::Impl { of_trait: false }) {
            return None;
        }
        Some(self.type_of(of).instantiate_identity().skip_norm_wip().ty_adt_def()?.did())
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// An empty cell for a static that stays empty.
    pub fn unset_static(&mut self, id: LocalDefId, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if !self.tr.stays_empty(id, t) {
            return Ok(None);
        }
        let shown = self.tr.ty(t, span)?;
        let value = self.expand_const(id.to_def_id(), ty::List::empty())?;
        Ok(Some(self.temp("unset", &shown, &value)))
    }
}
