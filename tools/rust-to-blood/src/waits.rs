//! `std::sync::Condvar`, which Blood has not.
//!
//! It can end a wait only where other threads change what the lock has. A lock that no thread
//! shares is a cell (see `locks.rs`), so there a wait either ends at once or never. Like taking a
//! lock twice, the second stops the program. A wait with a lock that threads may share is refused.
use crate::exprs::{Cx, Var};
use crate::tr::{R, no};
use rustc_middle::thir::{self, ExprKind, PatKind, StmtKind};
use rustc_middle::ty;
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// `let guard = condvar.wait_while(guard, |value| ..).unwrap()`. The value has the same variable.
    pub fn waited(&mut self, stmt: thir::StmtId) -> R<bool> {
        let thir = self.thir.clone();
        let StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &thir[stmt].kind else {
            return Ok(false);
        };
        let Some((_, args)) = self.unpoisoned_wait(*init) else { return Ok(false) };
        let span = self.span(*init);
        let PatKind::Binding { var, subpattern: None, .. } = &pattern.kind else {
            return no(span, "a pattern for the guard of a lock");
        };
        let ExprKind::VarRef { id } = &thir[self.peel(args[1])].kind else {
            return no(span, "a wait with a guard that no variable holds");
        };
        let ty::Adt(_, generic) = self.et(args[1]).kind() else { return no(span, "a wait without a guard") };
        let inner = self.tr.tcx.erase_and_anonymize_regions(generic.types().next().unwrap());
        if !self.tr.cells.contains(&inner) {
            self.tr.wanted.push(inner);
            return no(span, "a wait with a lock that threads may share");
        }
        let Some(Var::Text(text)) = self.vars.get(&id.0).cloned() else {
            return no(span, "a wait with a guard that is not known here");
        };
        self.check_unmoved(var.0)?;
        let condition = self.closure_of(args[2])?;
        let value = ty::Ty::new_mut_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, inner);
        let waits = self.apply(&condition, vec![(text.clone(), value)], span)?;
        self.push(format!("if {waits} {{ rs.panic<()>(\"a wait that no other thread can end\") }}"));
        self.vars.insert(var.0, Var::Text(text));
        Ok(true)
    }

    /// Whether this is the guard that such a statement takes, which it gives back.
    pub fn waits_with(&self, guard: thir::ExprId) -> bool {
        self.thir.stmts.iter().any(|stmt| match &stmt.kind {
            StmtKind::Let { initializer: Some(init), .. } => {
                self.unpoisoned_wait(*init).is_some_and(|(_, args)| self.peel(args[1]) == guard)
            }
            _ => false,
        })
    }

    fn unpoisoned_wait(&self, e: thir::ExprId) -> Option<(String, Vec<thir::ExprId>)> {
        self.without_poison(e).filter(|(name, _)| name == "Condvar::wait_while")
    }

    /// What else is called of a `Condvar`, which is `()`.
    pub fn condvar_call(&mut self, name: &str, span: Span) -> R<Option<String>> {
        Ok(Some(match name {
            "Condvar::new" | "Condvar::notify_one" | "Condvar::notify_all" => "()".into(),
            _ if name.starts_with("Condvar::") => return no(span, format!("`{name}`")),
            _ => return Ok(None),
        }))
    }
}
