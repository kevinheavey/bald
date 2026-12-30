//! `enum Sections<'a, I> { Single(option::IntoIter<&'a [u8]>), Multiple(I) }` with a `next` that only asks
//! the iterator in it.
//!
//! A `match` that makes one becomes two values, the item of the one and how many the other may give, and
//! the iterator goes over both, one after the other: one of them gives nothing.
use crate::exprs::Cx;
use crate::iters::{Pipe, Src, Stage};
use crate::models::generic_first;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::{AdtExpr, ExprId, ExprKind, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// What the arms of such a `match` give while it is written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Single,
    Count,
}

const HERE: &str = "a choice between iterators here";

fn bare(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    loop {
        e = match &thir[e].kind {
            ExprKind::Scope { value, .. } => *value,
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
            ExprKind::Block { block } if thir[*block].stmts.is_empty() && thir[*block].expr.is_some() => {
                thir[*block].expr.unwrap()
            }
            _ => return e,
        };
    }
}

impl<'tcx> Tr<'tcx> {
    /// Such a type: the variant with the `Option`, and the item.
    pub fn two_ways(&self, t: Ty<'tcx>) -> Option<(usize, Ty<'tcx>)> {
        let ty::Adt(def, args) = t.kind() else { return None };
        if !def.is_enum() || !def.did().is_local() || def.variants().len() != 2 {
            return None;
        }
        let fields: Vec<_> = (def.variants().iter())
            .map(|v| {
                let f = v.fields.iter().next().filter(|_| v.fields.len() == 1)?;
                Some(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)))
            })
            .collect::<Option<_>>()?;
        let maybe = |t: &Ty<'tcx>| matches!(t.kind(), ty::Adt(of, _) if self.path(of.did()) == "std::option::IntoIter");
        let [single] = (0..2).filter(|&i| maybe(&fields[i])).collect::<Vec<_>>()[..] else { return None };
        let item = generic_first(fields[single]);
        (self.is_copy(item) && self.is_iterator(fields[1 - single]) && self.only_asks(t)).then_some((single, item))
    }

    /// Whether `Iterator` is implemented by a `next` alone, `match self { A(x) => x.next(), B(x) => x.next() }`.
    fn only_asks(&self, t: Ty<'tcx>) -> bool {
        let Some(iterator) = self.tcx.get_diagnostic_item(rustc_span::sym::Iterator) else { return false };
        let Some(found) = self.trait_impl(t, Some(iterator), None) else { return false };
        let mut fns = self.tcx.associated_items(found).in_definition_order().filter(|i| i.is_fn());
        let (Some(next), None) = (fns.next(), fns.next()) else { return false };
        let Some((thir, body)) = next.def_id.as_local().and_then(|def| self.tcx.thir_body(def).ok()) else {
            return false;
        };
        let thir = thir.borrow();
        let ExprKind::Match { scrutinee, arms, .. } = &thir[bare(&thir, body)].kind else { return false };
        let itself = thir.params.iter().next().and_then(|p| p.pat.as_ref()).map(|p| &p.kind);
        let Some(PatKind::Binding { var: itself, .. }) = itself else { return false };
        let is = |e: ExprId, var| matches!(thir[bare(&thir, e)].kind, ExprKind::VarRef { id } if id == var);
        is(*scrutinee, *itself)
            && arms.iter().all(|&a| {
                let mut pat = &thir[a].pattern;
                while let PatKind::Deref { subpattern, .. } = &pat.kind {
                    pat = subpattern;
                }
                let PatKind::Variant { subpatterns, .. } = &pat.kind else { return false };
                let [field] = &subpatterns[..] else { return false };
                let PatKind::Binding { var, subpattern: None, .. } = &field.pattern.kind else { return false };
                let ExprKind::Call { ty, args, .. } = &thir[bare(&thir, thir[a].body)].kind else { return false };
                thir[a].guard.is_none()
                    && matches!(ty.kind(), ty::FnDef(def, _) if Some(*def) == self.tcx.lang_items().next_fn())
                    && is(args[0], *var)
            })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The iterator over what a `match` gives.
    pub fn two_ways_pipe(&mut self, e: ExprId, span: Span) -> R<Pipe<'tcx>> {
        let (Some((single, item)), ExprKind::Match { scrutinee, arms, .. }) =
            (self.tr.two_ways(self.et(e)), &self.thir.clone()[self.peel(e)].kind)
        else {
            return no(span, HERE);
        };
        let thir = self.thir.clone();
        if self.effects(*scrutinee) || arms.iter().any(|&a| thir[a].guard.is_some_and(|g| self.effects(g))) {
            // It is looked at twice.
            return no(span, HERE);
        }
        let mut other = None;
        for &a in arms {
            let ExprKind::Adt(adt) = &thir[bare(&thir, thir[a].body)].kind else { return no(span, HERE) };
            if adt.variant_index.as_usize() == single {
                continue;
            }
            if other.is_some() || crate::pats::binds(&thir[a].pattern) || thir[a].guard.is_some() {
                return no(span, HERE);
            }
            // The iterator is there in any case.
            if self.effects(adt.fields[0].expr) {
                return no(self.span(adt.fields[0].expr), "a choice between iterators that makes one of them");
            }
            other = Some(adt.fields[0].expr);
        }
        let Some(other) = other else { return no(span, HERE) };
        let mut sides = Vec::new();
        for (side, base, shown) in
            [(Side::Single, "one", format!("Option<{}>", self.tr.ty(item, span)?)), (Side::Count, "left", "u64".into())]
        {
            let outer = self.tr.side.replace(side);
            let value = self.val(e);
            self.tr.side = outer;
            sides.push(self.temp(base, &shown, &value?));
        }
        let (lines, mut second) = self.buffer(|cx| cx.pipeline(other))?;
        if !lines.is_empty() {
            return no(span, "a choice between iterators that take steps to make");
        }
        second.stages.push(Stage::Take(sides.pop().unwrap()));
        let of = |src| Pipe { src, stages: Vec::new(), item, from: item, live: false };
        let first = of(Src::Maybe { value: sides.pop().unwrap() });
        Ok(of(Src::Chain(Box::new(first), Box::new(second))))
    }

    /// What such a value is in an arm of that `match`.
    pub fn side_of(&mut self, adt: &AdtExpr<'tcx>, single: usize, side: Side, span: Span) -> R<String> {
        let is_single = adt.variant_index.as_usize() == single;
        match side {
            Side::Count => Ok(if is_single { "0u64" } else { "std.u64.MAX" }.into()),
            Side::Single if !is_single => Ok(".None".into()),
            Side::Single => {
                let ExprKind::Call { fun, args, .. } = &self.thir.clone()[self.peel(adt.fields[0].expr)].kind else {
                    return no(span, HERE);
                };
                let into = matches!(self.et(*fun).kind(), ty::FnDef(def, _) if self.std_name(*def) == "IntoIterator::into_iter");
                if !into || !self.tr.adt_is(self.et(args[0]), "Option") {
                    return no(span, HERE);
                }
                let outer = self.tr.side.take();
                let value = self.val(args[0]);
                self.tr.side = outer;
                value
            }
        }
    }
}
