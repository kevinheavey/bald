//! A `&mut` that a `match` or `if` gives, whose arms all lead to the same place but for its indices.
//!
//! The arms run as statements. Each one ends by keeping its indices in variables.
use crate::exprs::{Cx, inner};
use crate::lent::Sought;
use crate::tr::{R, no};
use rustc_hir::MatchSource;
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Clone)]
pub struct Landing<'tcx> {
    thir: Rc<Thir<'tcx>>,
    /// What gives the `&mut`, in each arm.
    ends: HashSet<ExprId>,
    sought: Sought,
    /// See `ways`.
    way: Option<crate::ways::Way<'tcx>>,
}

impl<'tcx> Landing<'tcx> {
    pub fn of_ways(cx: &Cx<'_, 'tcx>, e: ExprId, way: crate::ways::Way<'tcx>) -> Self {
        let mut ends = HashSet::new();
        cx.ends(e, &mut ends);
        Self { thir: cx.thir.clone(), ends, sought: Sought::default(), way: Some(way) }
    }

    pub fn is_done(&self) -> bool {
        self.ends.is_empty()
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The place that the `match` or `if` at `e` leads to.
    pub fn landed_place(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let mut ends = HashSet::new();
        self.ends(e, &mut ends);
        let sought = Sought { known: self.names(), refills: self.refills.len(), ..Sought::default() };
        let vars = self.vars.clone();
        self.landings.push(Landing { thir: self.thir.clone(), ends, sought, way: None });
        let done = self.buffer(|cx| cx.discard(e));
        let landing = self.landings.pop().unwrap();
        self.vars = vars;
        let (lines, ()) = done?;
        let Some(place) = landing.sought.place.filter(|_| landing.ends.is_empty()) else {
            return no(span, "a `&mut` value of this form");
        };
        for slot in &landing.sought.slots {
            self.push(format!("let {slot}: u64 = 0"));
        }
        self.out.extend(lines);
        Ok(place)
    }

    /// Whether the call with this argument is the value of an `if` or `match`.
    pub fn ends_an_arm(&self, arg: ExprId) -> bool {
        self.thir.exprs.iter_enumerated().any(|(e, x)| {
            let chooses = matches!(x.kind, ExprKind::If { .. } | ExprKind::Match { .. });
            chooses && x.ty.is_ref() && self.gives_call(e, arg)
        })
    }

    fn gives_call(&self, e: ExprId, arg: ExprId) -> bool {
        match &self.thir[inner(&self.thir, self.peel(e))].kind {
            ExprKind::If { then, else_opt: Some(other), .. } => {
                self.gives_call(*then, arg) || self.gives_call(*other, arg)
            }
            ExprKind::Match { arms, .. } => arms.iter().any(|a| self.gives_call(self.thir[*a].body, arg)),
            ExprKind::Block { block } => self.thir[*block].expr.is_some_and(|e| self.gives_call(e, arg)),
            ExprKind::Call { args, .. } => args.contains(&arg),
            _ => false,
        }
    }

    fn ends(&self, e: ExprId, found: &mut HashSet<ExprId>) {
        let e = self.peel(e);
        if self.et(e).is_never() {
            return;
        }
        match &self.thir[e].kind {
            ExprKind::NeverToAny { .. } => {}
            ExprKind::Match { arms, match_source: MatchSource::Normal, .. } => {
                arms.iter().for_each(|a| self.ends(self.thir[*a].body, found));
            }
            ExprKind::If { then, else_opt: Some(other), .. } => {
                self.ends(*then, found);
                self.ends(*other, found);
            }
            ExprKind::Block { block } if self.thir[*block].expr.is_some() => {
                self.ends(self.thir[*block].expr.unwrap(), found);
            }
            _ => {
                found.insert(e);
            }
        }
    }

    /// Whether `e` is the end of an arm. Its place is kept then.
    pub fn lands(&mut self, e: ExprId) -> R<bool> {
        let here = |l: &Landing<'tcx>| Rc::ptr_eq(&l.thir, &self.thir);
        let inner = self.peel(e);
        if !self.landings.last().is_some_and(|l| here(l) && l.ends.contains(&inner)) {
            return Ok(false);
        }
        let span = self.span(inner);
        let mut landing = self.landings.pop().unwrap();
        if let Some(way) = &landing.way {
            let done = self.end_way(inner, way);
            landing.ends.remove(&inner);
            self.landings.push(landing);
            return done.map(|()| true);
        }
        let open = self.refills.len();
        let done = self.mut_place(inner).and_then(|place| {
            self.put_back(open);
            self.sought(&place, &mut landing.sought, span)
        });
        // An arm that is written twice comes here twice.
        landing.ends.remove(&inner);
        self.landings.push(landing);
        done.map(|()| true)
    }
}
