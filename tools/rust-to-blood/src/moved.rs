//! Readers: structs with a view that a method points further along.

use crate::order::root;
use crate::tr::Tr;
use rustc_hir::HirId;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprKind, PatKind, StmtKind, Thir};
use rustc_middle::ty::{self, Ty, TypeVisitableExt};
use std::collections::HashSet;

impl<'tcx> Tr<'tcx> {
    /// Whether a function points a view inside what it is lent to a part of that same view.
    /// Blood takes the part for one of the struct, so the change is written where the struct is.
    pub fn moves_lent(&mut self, def: DefId) -> bool {
        let Some(id) = def.as_local() else { return false };
        if let Some(&known) = self.moved.get(&def) {
            return known;
        }
        self.moved.insert(def, false);
        if !matches!(self.tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            || self.tcx.hir_maybe_body_owned_by(id).is_none()
        {
            return false;
        }
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
        let thir = thir.borrow();
        let params: Vec<HirId> = (thir.params.iter())
            .filter(|p| {
                p.ty.ref_mutability() == Some(ty::Mutability::Mut)
                    && p.ty.peel_refs().is_adt()
                    && self.views(p.ty.peel_refs())
            })
            .filter_map(|p| match &p.pat.as_ref()?.kind {
                PatKind::Binding { var, .. } => Some(var.0),
                _ => None,
            })
            .collect();
        let output = self.tcx.fn_sig(def).skip_binder().skip_binder().output();
        let returns = self.views(output);
        let list = |t: ty::Ty<'tcx>| {
            let t = t.peel_refs();
            self.adt_is(t, "Vec") && t.walk().nth(1).and_then(|a| a.as_type()).is_some_and(|t| t.is_ref())
        };
        // Blood ties the references that a list holds to the list.
        let filters = (returns && thir.params.iter().any(|p| list(p.ty))).then(|| {
            let calls = thir.exprs.iter().filter_map(|e| match &e.kind {
                ExprKind::Call { ty, args, .. } => match ty.kind() {
                    ty::FnDef(def, _) => Some((*def, args.first().copied()?)),
                    _ => None,
                },
                _ => None,
            });
            let of = calls.filter(|(def, _)| {
                let path = self.path(*def);
                path.starts_with("std::vec::Vec::") && path.ends_with("::retain")
            });
            of.filter_map(|(_, list)| root(&thir, list)).collect::<Vec<_>>()
        });
        let found = params.into_iter().any(|param| {
            if filters.as_ref().is_some_and(|f| f.contains(&param)) {
                return true;
            }
            let parts = self.parts_of(&thir, param);
            thir.exprs.iter().any(|e| match &e.kind {
                ExprKind::Assign { lhs, rhs } => {
                    let t = thir[*lhs].ty;
                    root(&thir, *lhs) == Some(param)
                        && t.is_ref()
                        && matches!(t.peel_refs().kind(), ty::Slice(_) | ty::Str)
                        && mentions(&thir, thir[*rhs].span, &parts)
                }
                ExprKind::Call { ty, args, .. } => {
                    matches!(ty.kind(), ty::FnDef(..))
                        && args.iter().any(|&a| {
                            thir[a].ty.ref_mutability() == Some(ty::Mutability::Mut) && root(&thir, a) == Some(param)
                        })
                        && matches!(ty.kind(), ty::FnDef(def, _) if self.moves_lent(*def))
                }
                _ => false,
            })
        });
        self.moved.insert(def, found);
        found
    }

    /// The variables with views that come out of `of`, and `of`.
    fn parts_of(&self, thir: &Thir<'tcx>, of: HirId) -> HashSet<HirId> {
        let mut parts = HashSet::from([of]);
        loop {
            let before = parts.len();
            let mut take = |from: rustc_span::Span, pattern: &rustc_middle::thir::Pat<'tcx>| {
                if mentions(thir, from, &parts) {
                    let mut more = Vec::new();
                    pattern.walk_always(|p| match &p.kind {
                        PatKind::Binding { var, ty, .. } if self.views(*ty) => more.push(var.0),
                        _ => {}
                    });
                    parts.extend(more);
                }
            };
            for stmt in thir.stmts.iter() {
                if let StmtKind::Let { pattern, initializer: Some(from), .. } = &stmt.kind {
                    take(thir[*from].span, pattern);
                }
            }
            for e in thir.exprs.iter() {
                match &e.kind {
                    ExprKind::Let { expr, pat } => take(thir[*expr].span, pat),
                    ExprKind::Match { scrutinee, arms, .. } => {
                        for &arm in arms.iter() {
                            take(thir[*scrutinee].span, &thir[arm].pattern);
                        }
                    }
                    _ => {}
                }
            }
            if parts.len() == before {
                return parts;
            }
        }
    }

    fn views(&self, t: Ty<'tcx>) -> bool {
        // What a type parameter stands for isn't known here.
        t.is_ref() || t.has_param() || self.holds_view(t)
    }
}

/// Whether one of these variables is read there.
fn mentions(thir: &Thir<'_>, there: rustc_span::Span, vars: &HashSet<HirId>) -> bool {
    let there = there.source_callsite();
    thir.exprs.iter().any(|e| {
        matches!(&e.kind, ExprKind::VarRef { id } if vars.contains(&id.0)) && there.contains(e.span.source_callsite())
    })
}
