//! `let x = match … { … => Some(map.entry(k).or_default()), … => None }; x.map_or(0, |x| …)`: an
//! `Option<&mut T>` whose arms find different places, and that one closure uses next.
//!
//! Each arm that has a reference runs the closure and keeps what it gives.
use crate::exprs::{Clo, Cx, braces, is_literal};
use crate::landing::Landing;
use crate::tr::{R, no};
use rustc_hir::MatchSource;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// What each arm does with its reference: the closure, and the variable for its result.
#[derive(Clone)]
pub struct Way<'tcx> {
    clo: Clo<'tcx>,
    slot: String,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Leave such a `let` for the `map_or` right after it.
    pub fn bind_ways(&mut self, pat: &Pat<'tcx>, init: ExprId) -> bool {
        let PatKind::Binding { var, subpattern: None, mode, .. } = &pat.kind else { return false };
        let chooses = match &self.thir[self.peel(init)].kind {
            ExprKind::Match { match_source: MatchSource::Normal, .. } => true,
            ExprKind::If { else_opt, .. } => else_opt.is_some(),
            _ => false,
        };
        if !chooses || mode.1.is_mut() || self.tr.perhaps(self.et(init)).is_none() {
            return false;
        }
        let Some(next) = self.after_let(init) else { return false };
        let Some((name, args)) = self.lookup_call(next) else { return false };
        let named = |e: ExprId| matches!(&self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var.0);
        let once = self.thir.exprs.indices().filter(|&e| named(e)).count() == 1;
        let given = self.et(next);
        if name != "Option::map_or"
            || !once
            || !named(self.peel(args[0]))
            || !matches!(self.thir[self.peel(args[1])].kind, ExprKind::Literal { .. })
            || !matches!(self.et(args[2]).kind(), ty::Closure(..))
            || !self.tr.is_copy(given)
            || self.tr.refers(given)
        {
            return false;
        }
        self.ways.insert(var.0, init);
        true
    }

    /// The value of the statement or block end that follows a `let`.
    fn after_let(&self, init: ExprId) -> Option<ExprId> {
        let made = |s: &rustc_middle::thir::StmtId| match &self.thir[*s].kind {
            StmtKind::Let { initializer, .. } => *initializer == Some(init),
            StmtKind::Expr { .. } => false,
        };
        self.thir.blocks.iter().find_map(|block| {
            let at = block.stmts.iter().position(made)?;
            match block.stmts.get(at + 1) {
                Some(&next) => match &self.thir[next].kind {
                    StmtKind::Let { initializer, .. } => *initializer,
                    StmtKind::Expr { expr, .. } => Some(*expr),
                },
                None => block.expr,
            }
        })
    }

    /// `x.map_or(default, closure)` for an `x` that was left for it.
    pub fn each_way(&mut self, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let ExprKind::VarRef { id } = &self.thir[self.peel(args[0])].kind else { return Ok(None) };
        let Some(init) = self.ways.remove(&id.0) else { return Ok(None) };
        let clo = self.closure_of(args[2])?;
        let shown = self.tr.ty(output, span)?;
        let default = self.val(args[1])?;
        if !is_literal(&default) {
            return no(span, "`map_or` with this default");
        }
        let slot = self.fresh("mapped");
        self.push(format!("let {slot}: {shown} = {default}"));
        let vars = self.vars.clone();
        let way = Way { clo, slot: slot.clone() };
        self.landings.push(Landing::of_ways(self, init, way));
        let done = self.buffer(|cx| cx.discard(init));
        let landing = self.landings.pop().unwrap();
        self.vars = vars;
        let (lines, ()) = done?;
        if !landing.is_done() {
            return no(self.span(init), "an `Option<&mut T>` of this form");
        }
        self.out.extend(lines);
        Ok(Some(slot))
    }

    /// The end of an arm.
    pub fn end_way(&mut self, e: ExprId, way: &Way<'tcx>) -> R<()> {
        let span = self.span(e);
        let t = self.et(e);
        let e = self.peel(e);
        let thir = self.thir.clone();
        let given = match &thir[e].kind {
            ExprKind::Adt(adt) => match adt.fields.first() {
                Some(field) => field.expr,
                None => return Ok(()),
            },
            ExprKind::Call { fun, args, .. } => {
                if let ty::FnDef(def, _) = *self.et(*fun).kind()
                    && self.tr.tcx.is_constructor(def)
                {
                    args[0]
                } else if self.lookup_call(e).is_some_and(|(name, _)| name == "bool::then") {
                    let there = self.val(args[0])?;
                    let made = self.closure_of(args[1])?;
                    let (lines, ()) = self.buffer(|cx| {
                        let open = cx.refills.len();
                        let place = cx.apply_with(&made, Vec::new(), span, |cx, body| cx.lent_item(body))?;
                        cx.use_way(&place, t, way, open, span)
                    })?;
                    self.push(format!("if {there} {}", braces(&lines)));
                    return Ok(());
                } else {
                    return no(span, "an `Option<&mut T>` of this form");
                }
            }
            _ => return no(span, "an `Option<&mut T>` of this form"),
        };
        let open = self.refills.len();
        let place = self.lent_item(given)?;
        self.use_way(&place, t, way, open, span)
    }

    fn use_way(&mut self, place: &str, t: Ty<'tcx>, way: &Way<'tcx>, open: usize, span: Span) -> R<()> {
        let given = crate::models::generic_first(t);
        let value = self.apply(&way.clo, vec![(place.to_owned(), given)], span)?;
        self.push(format!("{} = {value}", way.slot));
        self.put_back(open);
        Ok(())
    }
}
