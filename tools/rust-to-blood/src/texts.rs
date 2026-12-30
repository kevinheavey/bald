//! Lists of texts that are made from bytes, one in each turn of a loop.
//!
//! Blood has to copy the bytes, and the copy ends with the turn. A list that only asks whether it
//! has a text can own its texts instead, and nothing shows the difference.
use crate::exprs::Cx;
use rustc_hir::HirId;
use rustc_middle::thir::{ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::DefId;

/// How `views` tells that the list with this name owns its texts.
pub fn own_texts(name: &str) -> String {
    format!("{name} owns its texts")
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a variable is such a list.
    pub fn lists_made_texts(&self, var: HirId, t: Ty<'tcx>) -> bool {
        let texts = self.tr.adt_is(t, "Vec") && crate::models::generic_first(t).is_ref();
        if !texts || !crate::models::generic_first(t).peel_refs().is_str() || !self.makes_text() {
            return false;
        }
        let mut asked = 0;
        for (id, e) in self.thir.exprs.iter_enumerated() {
            let ExprKind::Call { .. } = e.kind else { continue };
            let Some((name, args)) = self.lookup_call(id) else { continue };
            let known = matches!(name.as_str(), "Vec::push" | "slice::contains" | "Vec::len" | "Vec::is_empty");
            asked += usize::from(known && crate::order::root(&self.thir, args[0]) == Some(var));
        }
        let uses = self.thir.exprs.iter().filter(|e| match e.kind {
            ExprKind::VarRef { id } => id.0 == var,
            // It is used where this doesn't look.
            ExprKind::UpvarRef { var_hir_id, .. } => var_hir_id.0 == var,
            _ => false,
        });
        let captured = self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Closure(c) => c.upvars.iter().any(|&u| crate::order::root(&self.thir, u) == Some(var)),
            _ => false,
        });
        !captured && asked == uses.count()
    }

    /// Whether this body or a closure in it makes a text of bytes.
    fn makes_text(&self) -> bool {
        let look = |thir: &Thir<'tcx>, closures: &mut Vec<DefId>| {
            thir.exprs.iter().any(|e| {
                if let ExprKind::Closure(c) = &e.kind {
                    closures.push(c.closure_id.to_def_id());
                }
                matches!(e.ty.kind(), ty::FnDef(def, _) if self.tr.path(*def) == "std::str::from_utf8")
            })
        };
        let mut closures = Vec::new();
        let mut found = look(&self.thir, &mut closures);
        while let (false, Some(def)) = (found, closures.pop()) {
            if let Ok((thir, _)) = self.tr.tcx.thir_body(def.expect_local()) {
                found = look(&thir.borrow(), &mut closures);
            }
        }
        found
    }
}
