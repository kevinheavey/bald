//! `LazyRowSource::rows`: rows that the storage keeps, and that a cell remembers.
//!
//! Blood's cells take no views, so the rows are built at each look. They follow from fields that
//! never change, and nothing asks where they are.
use crate::exprs::{Clo, Cx, thir_of};
use crate::tr::{R, no};
use rustc_middle::thir::{ExprId, ExprKind, StmtId, StmtKind, Thir};
use rustc_middle::ty;
use rustc_span::Span;

/// The struct and its field, which `STRUCTS` leaves out.
const CELL: (&str, &str) = ("bald_input_facts::member::LazyRowSource", "rows");

/// The initial value of a `let`.
fn given(thir: &Thir<'_>, stmt: StmtId) -> Option<ExprId> {
    match thir[stmt].kind {
        StmtKind::Let { initializer, else_block: None, .. } => initializer,
        StmtKind::Expr { .. } | StmtKind::Let { .. } => None,
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `self.rows.get_or_init(|| { let slots = ..; let rows = ..; for .. { slot.write(row) } unsafe { .. } })`
    pub fn built_rows(&mut self, args: &[ExprId], span: Span) -> R<Option<String>> {
        let [cell, make] = *args else { return Ok(None) };
        let ExprKind::Field { lhs, name, .. } = self.thir[self.borrowed_arg(cell)].kind else { return Ok(None) };
        let ty::Adt(of, _) = self.et(lhs).kind() else { return Ok(None) };
        if of.is_struct()
            && (self.tr.full_path(of.did()).as_str(), of.non_enum_variant().fields[name].name.as_str()) != CELL
            || !of.is_struct()
        {
            return Ok(None);
        }
        let clo = self.closure_of(make)?;
        let Clo::Inline { def, args: generic, env } = &clo else { return no(span, "a function that builds rows") };
        let (thir, body) = thir_of(self.tr, *def)?;
        let rows = self.inside(thir, generic, (**env).clone(), |cx| {
            let ExprKind::Block { block } = cx.thir[cx.peel(body)].kind else {
                return no(span, "rows built like this");
            };
            let (stmts, end) = (cx.thir[block].stmts.clone(), cx.thir[block].expr);
            let changed = || no(span, "rows that are no longer built as src/built_rows.rs knows it");
            let [slots, rows, _write] = *stmts else { return changed() };
            let (Some(slots), Some(rows), Some(end)) = (given(&cx.thir, slots), given(&cx.thir, rows), end) else {
                return changed();
            };
            let slots = cx.et(slots).peel_refs().builtin_index();
            let pipe = cx.pipeline(rows)?;
            let item = pipe.item;
            let raw =
                slots.is_some_and(|t| cx.tr.adt_is(t, "MaybeUninit") && t.to_string().contains(&item.to_string()));
            if !raw || cx.et(end).peel_refs().builtin_index().is_none_or(|t| t != item) {
                return changed();
            }
            let list = cx.collected(pipe, span)?;
            cx.store_rows(&list, item, span)
        })?;
        Ok(Some(rows))
    }
}
