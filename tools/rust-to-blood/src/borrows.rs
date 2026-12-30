//! Borrows of a `RefCell` that Rust would find in conflict. Blood has no count of them, so where another
//! borrow could happen before one ends, the translation would go on where Rust panics.

use std::collections::HashSet;

use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;

use crate::exprs::{Cx, thir_of};
use crate::tr::{R, Tr, no};

/// A borrow: what is in the cell, the field that the cell is, and whether it is a `borrow_mut`.
struct Borrow<'tcx> {
    cell: Ty<'tcx>,
    field: Option<(DefId, usize)>,
    /// The variable, if it owns the cell.
    owner: Option<rustc_hir::HirId>,
    changes: bool,
}

fn peel(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    loop {
        e = match &thir[e].kind {
            ExprKind::Scope { value, .. } => *value,
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
            _ => return e,
        }
    }
}

impl<'tcx> Tr<'tcx> {
    fn mono(&self, t: Ty<'tcx>, args: GenericArgsRef<'tcx>) -> Ty<'tcx> {
        self.tcx.instantiate_and_normalize_erasing_regions(args, self.env(), ty::EarlyBinder::bind(self.tcx, t))
    }

    /// The borrow that an expression is, if it is one.
    fn borrow_at(&self, thir: &Thir<'tcx>, e: ExprId, args: GenericArgsRef<'tcx>) -> Option<Borrow<'tcx>> {
        let ExprKind::Call { fun, args: given, .. } = &thir[e].kind else { return None };
        let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return None };
        let of = self.tcx.inherent_impl_of_assoc(*def)?;
        let of = self.tcx.type_of(of).instantiate_identity().skip_norm_wip();
        if !self.adt_is(of, "RefCell") || self.tcx.item_name(*def).as_str() == "new" {
            return None;
        }
        let name = self.tcx.item_name(*def);
        let cell = self.mono(thir[*given.first()?].ty, args).peel_refs();
        let place = peel(thir, given[0]);
        let field = match &thir[place].kind {
            ExprKind::Field { lhs, name, .. } => {
                let adt = self.mono(thir[*lhs].ty, args).peel_refs().ty_adt_def();
                adt.map(|adt| (adt.did(), name.as_usize()))
            }
            _ => None,
        };
        let owner = match &thir[place].kind {
            ExprKind::VarRef { id } if !thir[place].ty.is_ref() => Some(id.0),
            ExprKind::UpvarRef { var_hir_id, .. } if !thir[place].ty.is_ref() => Some(var_hir_id.0),
            _ => None,
        };
        Some(Borrow { cell, field, owner, changes: name.as_str() != "borrow" })
    }

    /// Whether calling this can borrow the cell in conflict with `held`.
    fn borrows(&mut self, t: Ty<'tcx>, held: &Borrow<'tcx>, seen: &mut HashSet<(DefId, GenericArgsRef<'tcx>)>) -> bool {
        let (def, args) = match t.peel_refs().kind() {
            ty::Closure(def, args) => (*def, *args),
            ty::FnDef(def, args) => {
                let Some(args) = args.no_bound_vars() else { return true };
                let Ok(Some(found)) = ty::Instance::try_resolve(self.tcx, self.env(), *def, args) else {
                    return false;
                };
                (found.def_id(), found.args)
            }
            // What is called shows only when the program runs.
            ty::FnPtr(..) | ty::Dynamic(..) => return true,
            _ => return false,
        };
        let Some(local) = def.as_local() else { return false };
        if !seen.insert((def, args)) {
            return false;
        }
        // Looking at a function does not translate it.
        let known = self.translated.contains(&local);
        let found = thir_of(self, local);
        if !known {
            self.translated.remove(&local);
        }
        let Ok((thir, _)) = found else { return false };
        thir.exprs.indices().any(|e| self.conflicts(&thir, e, args, held, seen))
    }

    /// Whether this one expression can.
    fn conflicts(
        &mut self,
        thir: &Thir<'tcx>,
        e: ExprId,
        args: GenericArgsRef<'tcx>,
        held: &Borrow<'tcx>,
        seen: &mut HashSet<(DefId, GenericArgsRef<'tcx>)>,
    ) -> bool {
        if let Some(other) = self.borrow_at(thir, e, args) {
            return (held.changes || other.changes)
                && other.cell == held.cell
                && !matches!((other.field, held.field), (Some(a), Some(b)) if a != b)
                && !matches!((other.owner, held.owner), (Some(a), Some(b)) if a != b);
        }
        match &thir[e].kind {
            ExprKind::Closure(_) => {
                let t = self.mono(thir[e].ty, args);
                self.borrows(t, held, seen)
            }
            ExprKind::Call { fun, args: given, .. } => {
                let mut called = vec![thir[*fun].ty];
                called.extend(given.iter().map(|&a| thir[a].ty));
                called.into_iter().any(|t| {
                    let t = self.mono(t, args);
                    self.borrows(t, held, seen)
                })
            }
            _ => false,
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Refuse a borrow during which another one could be in conflict with it.
    pub fn borrowed_alone(&mut self, call: ExprId, span: Span) -> R<()> {
        let thir = self.thir.clone();
        let Some(held) = self.tr.borrow_at(&thir, call, self.args) else { return Ok(()) };
        let from = thir[call].span.source_callsite();
        let tcx = self.tr.tcx;
        // Rust ends it with the temporaries of this scope.
        let inside = thir.exprs.iter().find_map(|e| match e.kind {
            ExprKind::Scope { hir_id, .. } => Some(hir_id),
            _ => None,
        });
        let Some(inside) = inside else { return no(span, "a borrow of a `RefCell` in this body") };
        let tree = tcx.region_scope_tree(tcx.hir_enclosing_body_owner(inside));
        let Some(scope) = tree.temporary_scope(thir[call].temp_scope_id).temp_lifetime else {
            return no(span, "a borrow of a `RefCell` that is kept");
        };
        let lasts = scope.span(tcx, tree).source_callsite().to(from);
        for e in thir.exprs.indices() {
            let at = thir[e].span.source_callsite();
            if e != call
                && lasts.contains(at)
                && at.hi() > from.lo()
                && self.tr.conflicts(&thir, e, self.args, &held, &mut HashSet::new())
            {
                return no(span, "a borrow of a `RefCell` during which another one could fail");
            }
        }
        Ok(())
    }
}
