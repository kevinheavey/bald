//! `let rows: Vec<&mut [T]> = table.iter_mut().collect()`, whose rows are only gone through once.
//!
//! Blood has no list of `&mut`. The iterator takes the place of the list: while the rows are in use,
//! nothing else reads or changes the table, so it gives the same rows later.
use crate::exprs::{Cx, Var};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::R;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty;
use std::rc::Rc;

impl<'tcx> Cx<'_, 'tcx> {
    pub fn bind_rows(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let t = self.et(init);
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        if !self.tr.adt_is(t, "Vec") || !self.tr.is_rows(t) || !self.used_once(var.0) {
            return Ok(false);
        }
        let Some((collect, args)) = self.lookup_call(init) else { return Ok(false) };
        if collect != "Iterator::collect" {
            return Ok(false);
        }
        // What the iterator reads must all be lent with the rows: it has one argument, a `&mut` of
        // something that refers to nothing else.
        let source = self.peel(args[0]);
        let ExprKind::Call { args, .. } = &self.thir[source].kind else { return Ok(false) };
        let [given] = args[..] else { return Ok(false) };
        let ty::Ref(_, table, ty::Mutability::Mut) = *self.et(given).kind() else { return Ok(false) };
        if self.tr.refers(table) {
            return Ok(false);
        }
        let mut pipe = self.pipeline(source)?;
        if !self.gives_later(&pipe) {
            return Ok(false);
        }
        self.keep_pipe(&mut pipe, false)?;
        self.vars.insert(var.0, Var::Pipe(pipe));
        Ok(true)
    }

    /// Such rows as an argument of a function that is written out here, whose body is `callee`.
    pub fn pass_rows(&mut self, pat: &Pat<'tcx>, arg: ExprId, callee: &Rc<Thir<'tcx>>) -> bool {
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else { return false };
        if !self.tr.is_rows(self.et(arg)) {
            return false;
        }
        let Some(pipe) = self.pipe_place(arg) else { return false };
        let caller = std::mem::replace(&mut self.thir, callee.clone());
        let once = self.used_once(var.0);
        self.thir = caller;
        if once {
            self.vars.insert(var.0, Var::Pipe(pipe));
        }
        once
    }

    /// Whether going through it does nothing else.
    fn gives_later(&mut self, pipe: &Pipe<'tcx>) -> bool {
        matches!(pipe.src, Src::Slice { .. } | Src::Pieces { .. } | Src::Range { .. })
            && pipe.stages.iter().all(|stage| match stage {
                Stage::Map(clo, _) | Stage::Filter(clo) | Stage::Scan(clo, ..) => !self.closure_acts(clo),
                Stage::Enumerate(..) => true,
                _ => false,
            })
    }
}
