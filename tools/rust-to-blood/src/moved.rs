//! Readers: structs with a view that a method points further along.

use crate::exprs::Cx;
use crate::order::root;
use crate::tr::Tr;
use rustc_hir::HirId;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, PatKind, StmtKind, Thir};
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
            // What a pattern binds as a `&mut` is a place in the parameter too.
            let within = |of: Option<HirId>| {
                of.is_some_and(|of| {
                    of == param
                        || parts.contains(&of)
                            && thir.exprs.iter().any(|e| {
                                matches!(&e.kind, ExprKind::VarRef { id } if id.0 == of)
                                    && e.ty.ref_mutability() == Some(ty::Mutability::Mut)
                            })
                })
            };
            thir.exprs.iter().any(|e| match &e.kind {
                ExprKind::Assign { lhs, rhs } => {
                    let t = thir[*lhs].ty;
                    within(root(&thir, *lhs))
                        && t.is_ref()
                        && matches!(t.peel_refs().kind(), ty::Slice(_) | ty::Str)
                        && mentions(&thir, thir[*rhs].span, &parts)
                }
                // An iterator in an enum moves along as the enum is given another value.
                ExprKind::Call { args, .. }
                    if let Some(&first) = args.first()
                        && let ty::Ref(_, of, ty::Mutability::Mut) = *thir[first].ty.kind()
                        && self.kept_iter(of) =>
                {
                    root(&thir, first).is_some_and(|r| r != param && within(Some(r)))
                }
                ExprKind::Call { ty, args, .. } => {
                    matches!(ty.kind(), ty::FnDef(..))
                        && args.iter().any(|&a| {
                            thir[a].ty.ref_mutability() == Some(ty::Mutability::Mut) && root(&thir, a) == Some(param)
                        })
                        && matches!(ty.kind(), ty::FnDef(def, _) if self.moves_lent(self.called(*def, *ty)))
                }
                _ => false,
            })
        });
        let found = found || self.keeps_fields(&thir);
        self.moved.insert(def, found);
        found
    }

    /// Whether a function changes one field of a struct that it is lent while it still has views that it
    /// took out of others. Blood takes those for views of the struct, unless it sees where the struct is.
    pub fn keeps_fields(&self, thir: &Thir<'tcx>) -> bool {
        let lent = |t: Ty<'tcx>| {
            let of = t.peel_refs();
            t.ref_mutability() == Some(ty::Mutability::Mut) && of.is_adt() && !of.has_param() && self.holds_view(of)
        };
        let params: Vec<HirId> = (thir.params.iter().filter(|p| lent(p.ty)))
            .filter_map(|p| match &p.pat.as_ref()?.kind {
                PatKind::Binding { var, .. } => Some(var.0),
                _ => None,
            })
            .collect();
        params.into_iter().any(|param| {
            let mut views = Vec::new();
            for stmt in thir.stmts.iter() {
                let StmtKind::Let { pattern, initializer: Some(from), .. } = &stmt.kind else { continue };
                if bare_name(thir, *from) != Some(param) {
                    continue;
                }
                pattern.walk_always(|p| match &p.kind {
                    PatKind::Binding { var, ty, .. } if self.views(*ty) => views.push(var.0),
                    _ => {}
                });
            }
            if views.is_empty() {
                return false;
            }
            let changed = |x: &rustc_middle::thir::Expr<'tcx>| {
                let place = match &x.kind {
                    ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                    ExprKind::Borrow { arg, borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. } } => *arg,
                    _ => return false,
                };
                lent_field(thir, place).is_some_and(|(var, _)| var == param)
            };
            let loops: Vec<_> =
                thir.exprs.iter().filter(|x| matches!(x.kind, ExprKind::Loop { .. })).map(|x| x.span).collect();
            thir.exprs.iter().filter(|&x| changed(x)).any(|x| {
                let at = x.span.source_callsite();
                // What is before it in a loop comes after it too.
                let around = loops.iter().map(|l| l.source_callsite()).filter(|l| l.contains(at));
                let from = around.map(|l| l.lo()).min().unwrap_or(at.lo());
                thir.exprs.iter().any(|e| {
                    matches!(&e.kind, ExprKind::VarRef { id } if views.contains(&id.0))
                        && e.span.source_callsite().lo() >= from
                })
            })
        })
    }

    /// The function that a call by this name reaches, if its types are known.
    fn called(&self, def: DefId, ty: Ty<'tcx>) -> DefId {
        let ty::FnDef(_, args) = self.tcx.erase_and_anonymize_regions(ty).kind() else { return def };
        let Some(args) = args.no_bound_vars().filter(|args| !args.has_param()) else { return def };
        match ty::Instance::try_resolve(self.tcx, self.env(), def, args) {
            Ok(Some(found)) => found.def_id(),
            _ => def,
        }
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

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this is a view in a field of a struct lent to a function, which changes only other fields of
    /// it. Blood takes a variable with that view for one of the struct, so the field is read where it is used.
    pub fn reads_lent_field(&self, e: ExprId) -> bool {
        let thir = &self.thir;
        let t = self.et(e);
        if t.ref_mutability() != Some(ty::Mutability::Not) || !matches!(t.peel_refs().kind(), ty::Slice(_) | ty::Str) {
            return false;
        }
        let Some((of, field)) = lent_field(thir, e) else { return false };
        let name = |x: &rustc_middle::thir::Expr<'tcx>| matches!(&x.kind, ExprKind::VarRef { id } if id.0 == of);
        let lent = thir.exprs.iter().find(|&x| name(x)).is_some_and(|x| {
            x.ty.ref_mutability() == Some(ty::Mutability::Mut)
                && self.root_text(e).is_some_and(|n| self.params.iter().any(|(given, _)| *given == n))
        });
        let fields = thir
            .exprs
            .iter()
            .filter(|x| matches!(&x.kind, ExprKind::Field { lhs, .. } if bare_name(thir, *lhs) == Some(of)));
        // The struct is used in no other way, not even by a closure.
        let whole = thir.exprs.iter().filter(|&x| name(x)).count() != fields.count();
        let closed = thir.exprs.iter().any(|x| match &x.kind {
            ExprKind::Closure(made) => {
                let captures = self.tr.tcx.closure_captures(made.closure_id);
                captures.iter().any(|c| c.get_root_variable() == of)
            }
            _ => false,
        });
        let mut other = false;
        let same = thir.exprs.iter().any(|x| {
            let changed = match &x.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                ExprKind::Borrow { arg, borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. } } => *arg,
                _ => return false,
            };
            let place = lent_field(thir, changed).filter(|(var, _)| *var == of);
            other |= place.is_some_and(|(_, at)| at != field);
            place.is_some_and(|(_, at)| at == field)
        });
        lent && !whole && !closed && other && !same
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether the function changes another field of the struct with views that `place` is a field of.
    pub fn changes_beside(&self, place: &str) -> bool {
        let Some((of, field)) = place.split_once('.') else { return false };
        let lent = |t: Ty<'tcx>| t.ref_mutability() == Some(ty::Mutability::Mut) && self.tr.holds_view(t.peel_refs());
        let Some(&(_, t)) = self.params.iter().find(|(name, t)| name == of && lent(*t)) else { return false };
        let ty::Adt(def, _) = t.peel_refs().kind() else { return false };
        if !def.is_struct() {
            return false;
        }
        let names: Vec<_> = def.non_enum_variant().fields.iter().map(crate::tr::field_name).collect();
        self.thir.exprs.iter().any(|x| {
            let changed = match &x.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                ExprKind::Borrow { arg, borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. } } => *arg,
                _ => return false,
            };
            lent_field(&self.thir, changed).is_some_and(|(var, at)| {
                // In a function that is written out, a variable of another type may have the name.
                names.get(at).is_some_and(|n| n != field)
                    && matches!(self.vars.get(&var), Some(crate::exprs::Var::Text(name)) if name == of)
            })
        })
    }
}

/// The variable of the struct that a place is in, and the field of it.
fn lent_field(thir: &Thir<'_>, e: ExprId) -> Option<(HirId, usize)> {
    match &thir[e].kind {
        ExprKind::Scope { value, .. } => lent_field(thir, *value),
        ExprKind::Field { lhs, name, .. } => {
            lent_field(thir, *lhs).or_else(|| Some((bare_name(thir, *lhs)?, name.as_usize())))
        }
        ExprKind::Index { lhs, .. } => lent_field(thir, *lhs),
        ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => lent_field(thir, *arg),
        _ => None,
    }
}

/// The variable that this names, if it does nothing else.
fn bare_name(thir: &Thir<'_>, e: ExprId) -> Option<HirId> {
    match &thir[e].kind {
        ExprKind::VarRef { id } => Some(id.0),
        ExprKind::Scope { value, .. } => bare_name(thir, *value),
        ExprKind::Deref { arg } => bare_name(thir, *arg),
        _ => None,
    }
}

/// Whether one of these variables is read there.
fn mentions(thir: &Thir<'_>, there: rustc_span::Span, vars: &HashSet<HirId>) -> bool {
    let there = there.source_callsite();
    thir.exprs.iter().any(|e| {
        matches!(&e.kind, ExprKind::VarRef { id } if vars.contains(&id.0)) && there.contains(e.span.source_callsite())
    })
}
