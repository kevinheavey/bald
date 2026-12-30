//! `let (a, rest) = match x { .. => (Some(a), [].iter()), .. => (None, b.iter()) }`.
//!
//! A slice iterator that nothing has read yet is the slice, so the arms give slices and the variable
//! is an iterator over the one that was chosen. An empty list is `.None`: Blood would tie what the
//! items are put into to a list that is made here.
use crate::exprs::{Cx, Var};
use crate::iters::{Pipe, Src};
use crate::tr::{R, Tr};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};

impl<'tcx> Tr<'tcx> {
    /// `&[T]` for a `slice::Iter<T>`, where all of those are new.
    pub fn unread_slice(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        if self.iters_unread { self.slice_iter(t) } else { None }
    }

    fn slice_iter(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        (self.path(def.did()) == "std::slice::Iter").then(|| {
            let slice = Ty::new_slice(self.tcx, args.types().next().unwrap());
            Ty::new_imm_ref(self.tcx, self.tcx.lifetimes.re_erased, slice)
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn bind_chosen_iter(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let t = self.et(init);
        let (PatKind::Leaf { subpatterns }, ty::Tuple(parts)) = (&pat.kind, t.kind()) else { return Ok(false) };
        if !matches!(self.thir[self.peel(init)].kind, ExprKind::Match { .. }) {
            return Ok(false);
        }
        let slices: Vec<_> = parts.iter().map(|t| self.tr.slice_iter(t)).collect();
        // One that is read more than once would have to remember where it is.
        let good = |p: &Pat<'tcx>| match &p.kind {
            PatKind::Binding { var, subpattern: None, .. } => self.used_once(var.0),
            _ => false,
        };
        if slices.iter().all(Option::is_none)
            || subpatterns.len() != parts.len()
            || !subpatterns.iter().all(|p| slices[p.field.as_usize()].is_none() || good(&p.pattern))
        {
            return Ok(false);
        }
        let span = pat.span.source_callsite();
        let outer = std::mem::replace(&mut self.tr.iters_unread, true);
        let made = self.tr.ty(t, span).and_then(|shown| Ok((shown, self.val(init)?)));
        self.tr.iters_unread = outer;
        let (shown, value) = made?;
        let whole = self.temp("chosen", &shown, &value);
        self.fixed.insert(whole.clone());
        for part in subpatterns {
            let i = part.field.as_usize();
            let text = format!("{whole}.{i}");
            match &part.pattern.kind {
                PatKind::Binding { var, .. } if slices[i].is_some() => {
                    let item = self.item_of(parts[i]);
                    let of = |src, item| Pipe { src, stages: Vec::new(), item, from: item, live: false };
                    let slice = of(Src::Maybe { value: text }, slices[i].unwrap());
                    self.vars.insert(var.0, Var::Pipe(of(Src::Flat(Box::new(slice), None), item)));
                }
                _ => self.bind(&part.pattern, &text, parts[i])?,
            }
        }
        Ok(true)
    }

    /// `x.iter()` as a value.
    pub fn unread_iter(&mut self, x: ExprId) -> R<String> {
        let of = self.et(self.uncoerced(x)).peel_refs();
        if let ty::Array(_, n) = of.kind()
            && n.try_to_target_usize(self.tr.tcx) == Some(0)
        {
            return Ok(".None".into());
        }
        Ok(format!(".Some({})", self.val(x)?))
    }
}
