//! `Option<&mut T>` from `iter_mut().find(…)`, `filter` and `and_then`, looked for where it is used.
use crate::exprs::{Clo, Cx, braces, has_return};
use crate::lent::Sought;
use crate::models::generic_first;
use crate::pats::is_mut_ref;
use crate::tr::{R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::Ty;
use rustc_span::Span;

/// Lookups with a condition, or in what another one finds.
const SEARCHES: &[&str] = &["Iterator::find", "Option::filter", "Option::and_then"];

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this is one of `SEARCHES` that this module writes out.
    pub fn is_search(&self, e: ExprId) -> bool {
        let t = self.et(e);
        if !self.tr.adt_is(t, "Option") || !is_mut_ref(generic_first(t)) {
            return false;
        }
        match self.lookup_call(e) {
            Some((name, args)) if name == "Iterator::find" => self.items_of(args[0]).is_some(),
            Some((name, args)) if name == "Option::filter" => self.is_mut_lookup(args[0]),
            // `at.map(|i| &mut list[i])`
            Some((name, args)) if name == "Option::map" => !is_mut_ref(generic_first(self.et(args[0]))),
            Some((name, _)) => SEARCHES.contains(&name.as_str()),
            None => false,
        }
    }

    /// `x` in `x.iter_mut()`
    fn items_of(&self, e: ExprId) -> Option<ExprId> {
        let (name, args) = self.lookup_call(self.borrowed_arg(e))?;
        (name == "slice::iter_mut").then(|| args[0])
    }

    /// The first item that a closure accepts.
    pub fn seek_first(&mut self, args: &[ExprId], sought: &mut Sought, span: Span) -> R<()> {
        let Some(list) = self.items_of(args[0]) else { return no(span, "this way to make an `Option<&mut T>`") };
        let list = self.mut_place(list)?;
        let list = self.settled_place(&list)?;
        let clo = self.closure_of(args[1])?;
        let given = self.closure_sig(&clo, span)?.0[0];
        let at = self.temp("at", "u64", "0");
        let item = format!("{list}[{at}]");
        let (lines, ()) = self.buffer(|cx| {
            let good = cx.apply_apart(&clo, vec![(item.clone(), given)], span)?;
            let (mut lines, ()) = cx.buffer(|cx| cx.sought(&item, sought, span))?;
            lines.push("break".into());
            cx.push(format!("if {good} {}", braces(&lines)));
            cx.push(format!("{at} += 1"));
            Ok(())
        })?;
        self.push(format!("while {at} < {list}.len() {}", braces(&lines)));
        Ok(())
    }

    /// `x.and_then(f)` where `f` looks something up in what `x` is or finds. With `map`, `f` gives
    /// the place.
    pub fn seek_then(&mut self, args: &[ExprId], map: bool, sought: &mut Sought, span: Span) -> R<()> {
        let of = generic_first(self.et(args[0]));
        let clo = self.closure_of(args[1])?;
        if let Clo::Inline { def, .. } = &clo
            && has_return(&crate::exprs::thir_of(self.tr, *def)?.0)
        {
            return no(span, "a lookup in a closure that returns early");
        }
        let within = |cx: &mut Self, x: String, t: Ty<'tcx>, sought: &mut Sought| {
            cx.apply_with(&clo, vec![(x, t)], span, |cx, body| {
                if !map {
                    return cx.seek(body, sought);
                }
                let place = cx.mut_place(body)?;
                cx.sought(&place, sought, span)
            })
        };
        if is_mut_ref(of) {
            let Some((cond, place)) = self.mut_lookup(args[0])? else { return no(span, "`and_then` on this lookup") };
            let (lines, ()) = self.buffer(|cx| within(cx, place, of, sought))?;
            self.push(format!("if {cond} {}", braces(&lines)));
            return Ok(());
        }
        let text = self.val(args[0])?;
        let x = self.fresh("x");
        let (lines, ()) = self.buffer(|cx| within(cx, x.clone(), of, sought))?;
        self.push(format!("if {text} is .Some({x}) {}", braces(&lines)));
        Ok(())
    }
}
