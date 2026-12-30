//! `for child in e.children_mut()`, where that function picks the `&mut` in an enum with a `match` and
//! chains them.
//!
//! Blood has no value for them. The `match` is written out, and each arm runs the body for its own ones.
use crate::carried::Frame;
use crate::exprs::{Cx, Target, Var, braces, thir_of};
use crate::models::generic_first;
use crate::pats::is_mut_ref;
use crate::tr::{R, no};
use rustc_hir::HirId;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{self, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, GenericArgsRef};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Such a loop, while the `match` is written.
pub struct Children<'tcx> {
    thir: Rc<Thir<'tcx>>,
    /// The tuples that the arms give.
    ends: HashSet<ExprId>,
    /// The part of the tuple for each link of the chain, and which part of an item is given.
    links: Vec<(usize, String)>,
    frame: Frame<'tcx>,
    uses: crate::guards::Uses,
    exits: Vec<ExprId>,
    splits: Vec<crate::guards::Split>,
    child: HirId,
    body: ExprId,
}

/// The function, its arguments, the `match`, its arms' tuples and the links of the chain.
type Found<'tcx> = (DefId, GenericArgsRef<'tcx>, Vec<ExprId>, ExprId, HashSet<ExprId>, Vec<(usize, String)>);

/// Where a pattern finds the one name that it has.
fn way(pat: &Pat<'_>, var: HirId) -> Option<String> {
    match &pat.kind {
        PatKind::Binding { var: v, subpattern: None, .. } => (v.0 == var).then(String::new),
        PatKind::Deref { subpattern, .. } => way(subpattern, var),
        PatKind::Leaf { subpatterns } if matches!(pat.ty.kind(), ty::Tuple(_)) => {
            subpatterns.iter().find_map(|s| Some(format!(".{}{}", s.field.as_usize(), way(&s.pattern, var)?)))
        }
        _ => None,
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The links of `a.into_iter().chain(b).chain(rest.map(|(_, e)| e))` in their order.
    fn links(&self, e: ExprId, of: &HashMap<HirId, usize>, found: &mut Vec<(usize, String)>) -> Option<()> {
        let e = self.peel(e);
        if let ExprKind::VarRef { id } = &self.thir[e].kind {
            found.push((*of.get(&id.0)?, String::new()));
            return Some(());
        }
        let (name, args) = self.lookup_call(e)?;
        match name.as_str() {
            "IntoIterator::into_iter" | "Option::into_iter" => self.links(args[0], of, found),
            "Iterator::chain" => {
                self.links(args[0], of, found)?;
                self.links(args[1], of, found)
            }
            "Iterator::map" => {
                let ExprKind::Closure(made) = &self.thir[self.peel(args[1])].kind else { return None };
                let (thir, body) = self.tr.tcx.thir_body(made.closure_id).ok()?;
                let thir = thir.borrow();
                let mut body = body;
                let var = loop {
                    body = match &thir[body].kind {
                        ExprKind::Scope { value, .. } => *value,
                        ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                        ExprKind::VarRef { id } => break id.0,
                        ExprKind::Block { block } if thir[*block].stmts.is_empty() => thir[*block].expr?,
                        _ => return None,
                    };
                };
                let way = way(thir.params.iter().nth(1)?.pat.as_ref()?, var)?;
                let before = found.len();
                self.links(args[0], of, found)?;
                found[before..].iter_mut().for_each(|link| link.1.push_str(&way));
                Some(())
            }
            _ => None,
        }
    }

    fn picks_children(&mut self, from: ExprId, span: Span) -> R<Option<Found<'tcx>>> {
        let mut from = self.peel(from);
        while let Some((name, args)) = self.lookup_call(from).filter(|(name, _)| name == "IntoIterator::into_iter") {
            debug_assert!(!name.is_empty());
            from = self.peel(args[0]);
        }
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[from].kind else { return Ok(None) };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return Ok(None) };
        let t = self.et(from);
        if !def.is_local() || !self.tr.is_iterator(t) || !is_mut_ref(self.item_of(t)) {
            return Ok(None);
        }
        let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
        if !def.is_local() || self.tr.tcx.is_constructor(def) {
            return Ok(None);
        }
        let (thir, body) = thir_of(self.tr, def.expect_local())?;
        let outer = std::mem::replace(&mut self.thir, thir);
        let found = self.chained_parts(body);
        self.thir = outer;
        Ok(found.map(|(init, ends, links)| (def, generic, args.to_vec(), init, ends, links)))
    }

    /// `let (a, b) = match x { … => (…, …) }; a.into_iter().chain(b)`
    fn chained_parts(&self, body: ExprId) -> Option<(ExprId, HashSet<ExprId>, Vec<(usize, String)>)> {
        let ExprKind::Block { block } = &self.thir[self.peel(body)].kind else { return None };
        let block = &self.thir[*block];
        let [stmt] = block.stmts[..] else { return None };
        let thir::StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &self.thir[stmt].kind
        else {
            return None;
        };
        let PatKind::Leaf { subpatterns } = &pattern.kind else { return None };
        let mut of = HashMap::new();
        for sub in subpatterns.iter() {
            match &sub.pattern.kind {
                PatKind::Binding { var, subpattern: None, .. } => {
                    of.insert(var.0, sub.field.as_usize());
                }
                _ => return None,
            }
        }
        let init = self.peel(*init);
        let ExprKind::Match { arms, match_source: rustc_hir::MatchSource::Normal, .. } = &self.thir[init].kind else {
            return None;
        };
        let ends: HashSet<ExprId> = arms.iter().map(|&a| self.peel(self.thir[a].body)).collect();
        let mut links = Vec::new();
        self.links(block.expr?, &of, &mut links)?;
        // Each part is made when the arm is taken, so nothing in it may act.
        let all = links.iter().map(|l| l.0).collect::<HashSet<_>>().len() == links.len() && links.len() == of.len();
        let tuples = ends.iter().all(|&e| matches!(self.thir[e].kind, ExprKind::Tuple { .. }));
        (all && tuples && arms.iter().all(|&a| self.thir[a].guard.is_none())).then_some((init, ends, links))
    }

    /// `for pat in from { body }` for such a function. `false` if it is something else.
    pub fn loop_over_children(
        &mut self,
        from: ExprId,
        pat: &Pat<'tcx>,
        body: ExprId,
        scopes: &[Target],
        span: Span,
    ) -> R<bool> {
        let Some((def, generic, args, init, ends, links)) = self.picks_children(from, span)? else {
            return Ok(false);
        };
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else {
            return no(span, "this pattern for a `&mut` out of an enum");
        };
        if self.drops {
            return no(span, "a loop over the `&mut` in an enum, beside a value that must be dropped");
        }
        let there = self.thir[body].span;
        let jumps = self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Break { label, .. } | ExprKind::Continue { label } => {
                there.contains(e.span) && scopes.contains(&Target::Scope(*label))
            }
            _ => false,
        });
        if jumps {
            return no(span, "a jump in a loop over the `&mut` in an enum");
        }
        let children = Children {
            thir: self.thir.clone(),
            ends,
            links,
            frame: self.frame(),
            uses: self.uses.clone(),
            exits: self.exits.clone(),
            splits: self.splits.clone(),
            child: var.0,
            body,
        };
        self.expand_call(def, generic, &args, span, |cx, _| {
            cx.children.push(Children { thir: cx.thir.clone(), ..children });
            let done = cx.discard(init);
            cx.children.pop();
            done
        })?;
        Ok(true)
    }

    /// Whether `e` is what an arm gives to such a loop. The body is written for it then.
    pub fn meets_children(&mut self, e: ExprId) -> R<bool> {
        let e = self.peel(e);
        if !self.children.last().is_some_and(|c| Rc::ptr_eq(&c.thir, &self.thir) && c.ends.contains(&e)) {
            return Ok(false);
        }
        let children = self.children.pop().unwrap();
        let ExprKind::Tuple { fields } = &children.thir[e].kind else { unreachable!() };
        let mut done = Ok(());
        for (at, way) in &children.links {
            done = done.and_then(|()| self.link(fields[*at], way, &children));
        }
        self.children.push(children);
        done.map(|()| true)
    }

    fn link(&mut self, part: ExprId, way: &str, children: &Children<'tcx>) -> R<()> {
        let (part, span) = (self.peel(part), self.span(part));
        let form = "a loop over this `&mut` in an enum";
        let thir = self.thir.clone();
        if let ExprKind::Adt(adt) = &thir[part].kind {
            let Some(value) = adt.fields.first() else { return Ok(()) };
            let lines = self.returned(|cx| {
                let place = cx.mut_place(value.expr)?;
                cx.child(format!("{place}{way}"), children)
            })?;
            self.out.extend(lines);
            return Ok(());
        }
        let Some((name, args)) = self.lookup_call(part) else { return no(span, form) };
        match name.as_str() {
            "slice::iter_mut" => {
                let mut of = self.peel(args[0]);
                while let ExprKind::Borrow { arg, .. }
                | ExprKind::Deref { arg }
                | ExprKind::PointerCoercion { source: arg, .. } = &thir[of].kind
                {
                    of = self.peel(*arg);
                }
                if matches!(&thir[of].kind, ExprKind::Array { fields } if fields.is_empty()) {
                    return Ok(());
                }
                let place = self.mut_place(args[0])?;
                let place = self.settled_place(&place)?;
                let at = self.fresh("i");
                self.fixed.insert(at.clone());
                let lines = self.returned(|cx| cx.child(format!("{place}[{at}]{way}"), children))?;
                self.push(format!("for {at} in 0..{place}.len() {}", braces(&lines)));
                Ok(())
            }
            "Option::as_mut" | "Option::as_deref_mut" => {
                let item = generic_first(self.et(args[0]).peel_refs());
                let place = self.mut_place(args[0])?;
                let place = self.settled_place(&place)?;
                let shown = self.tr.ty(item, span)?;
                let boxed = name == "Option::as_deref_mut";
                if boxed && item.boxed_ty().is_none() {
                    return no(span, form);
                }
                let lines = self.returned(|cx| {
                    let none = vec![format!("rs.panic<{shown}>(\"unreachable\")")];
                    let mut lent = cx.lend(&place, item, none, span)?;
                    if boxed {
                        lent = cx.unboxed(&lent, item.boxed_ty().unwrap(), span)?;
                    }
                    cx.child(format!("{lent}{way}"), children)
                })?;
                self.push(format!("if {place} is .Some(_) {}", braces(&lines)));
                Ok(())
            }
            _ => no(span, form),
        }
    }

    /// Lines after which everything that was taken out in them is back.
    fn returned(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<Vec<String>> {
        let done = self.buffer(|cx| {
            let (open, held) = (cx.refills.len(), cx.held.len());
            f(cx)?;
            cx.close(open, held, None).map(|_| ())
        });
        done.map(|d| d.0)
    }

    /// The body of the loop for one of them.
    fn child(&mut self, place: String, children: &Children<'tcx>) -> R<()> {
        let mut frame = children.frame.clone();
        frame.never = self.never.clone();
        frame.vars.insert(children.child, Var::Text(place));
        let before = self.swap(frame);
        let uses = std::mem::replace(&mut self.uses, children.uses.clone());
        let exits = std::mem::replace(&mut self.exits, children.exits.clone());
        let splits = std::mem::replace(&mut self.splits, children.splits.clone());
        let done = self.body(children.body, true);
        (self.uses, self.exits, self.splits) = (uses, exits, splits);
        self.swap(before);
        self.out.extend(done?);
        Ok(())
    }
}
