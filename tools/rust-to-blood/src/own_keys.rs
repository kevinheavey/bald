//! Items of a hash table that go into another one under the keys that they had.
//!
//! No two have the same key then, so the order that they come in can't be seen.
use crate::exprs::{Clo, Cx};
use crate::iters::{Pipe, Stage};
use crate::tr::Tr;
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty;

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether the pairs still have the keys of their table after the stages of this pipe.
    pub fn keeps_keys(&self, pipe: &Pipe<'tcx>) -> bool {
        pipe.stages.iter().all(|stage| match stage {
            Stage::Filter(_) | Stage::Cloned | Stage::Lent => true,
            Stage::Map(clo, _) => self.passes_key(clo, false),
            Stage::FilterMap(clo, _) => self.passes_key(clo, true),
            _ => false,
        })
    }

    /// Whether a closure is `|(key, ..)| (key, ..)`, or with `Some` around that.
    fn passes_key(&self, clo: &Clo<'tcx>, some: bool) -> bool {
        let Clo::Inline { def, .. } = clo else { return false };
        let Ok((thir, body)) = self.tr.tcx.thir_body(*def) else { return false };
        let thir = thir.borrow();
        let Some(key) = thir.params.iter().nth(1).and_then(|p| first_of(p.pat.as_deref()?)) else { return false };
        // Early on, only `?` leaves, with `None`.
        let early = thir.exprs.iter().all(|e| match &e.kind {
            ExprKind::Return { value: Some(value) } => self.gives_residual(&thir, *value),
            ExprKind::Return { value: None } => false,
            _ => true,
        });
        early && !self.is_mutable(key) && self.is_pair(&thir, body, key, some)
    }

    fn gives_residual(&self, thir: &Thir<'tcx>, e: ExprId) -> bool {
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.gives_residual(thir, *value),
            ExprKind::Call { ty, .. } => {
                matches!(ty.kind(), ty::FnDef(def, _) if self.tr.tcx.item_name(*def).as_str() == "from_residual")
            }
            _ => false,
        }
    }

    fn is_pair(&self, thir: &Thir<'tcx>, e: ExprId, key: HirId, some: bool) -> bool {
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.is_pair(thir, *value, key, some),
            ExprKind::Block { block } => thir[*block].expr.is_some_and(|e| self.is_pair(thir, e, key, some)),
            ExprKind::Adt(adt) if some && self.tr.adt_is(thir[e].ty, "Option") => match &*adt.fields {
                [value] => self.is_pair(thir, value.expr, key, false),
                // `None`
                _ => true,
            },
            ExprKind::Call { ty, args, .. }
                if some
                    && matches!(ty.kind(), ty::FnDef(def, _) if self.tr.tcx.item_name(self.tr.tcx.parent(*def)).as_str() == "Some") =>
            {
                self.is_pair(thir, args[0], key, false)
            }
            ExprKind::Tuple { fields } if !some && fields.len() == 2 => is_whole(self.tr, thir, fields[0], key),
            _ => false,
        }
    }
}

/// The variable for the first part of a pair.
fn first_of(pat: &Pat<'_>) -> Option<HirId> {
    match &pat.kind {
        PatKind::Leaf { subpatterns } => {
            let first = subpatterns.iter().find(|p| p.field.as_usize() == 0)?;
            let mut pat = &first.pattern;
            while let PatKind::Deref { subpattern, .. } = &pat.kind {
                pat = subpattern;
            }
            match &pat.kind {
                PatKind::Binding { var, subpattern: None, .. } => Some(var.0),
                _ => None,
            }
        }
        PatKind::Deref { subpattern, .. } => first_of(subpattern),
        _ => None,
    }
}

/// Whether this is the variable, or a reference to it.
fn is_whole<'tcx>(tr: &Tr<'tcx>, thir: &Thir<'tcx>, e: ExprId, key: HirId) -> bool {
    match &thir[e].kind {
        ExprKind::Scope { value, .. } => is_whole(tr, thir, *value, key),
        ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => is_whole(tr, thir, *arg, key),
        ExprKind::VarRef { id } => id.0 == key,
        // The same text or list in another form.
        ExprKind::Call { ty, args, .. } if let ty::FnDef(def, _) = ty.kind() => {
            let name = tr.tcx.item_name(*def);
            let same = ["as_str", "as_slice", "as_bytes", "clone", "to_owned", "to_vec", "deref"];
            let Some(&of) = args.first() else { return false };
            let t = thir[of].ty.peel_refs();
            let plain = t.is_str() || t.is_slice() || tr.adt_is(t, "String") || tr.adt_is(t, "Vec");
            args.len() == 1 && plain && same.contains(&name.as_str()) && is_whole(tr, thir, of, key)
        }
        _ => false,
    }
}
