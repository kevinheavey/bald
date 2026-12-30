//! Whether a `zip` evaluates one item more of its first part when the second one ends.
//!
//! `next` does in general, but not where Rust's `std` reads both parts by position. Its own trait
//! says which iterators those are.
use crate::effects::calls;
use crate::exprs::{Clo, Cx, thir_of};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, Tr, no};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::mir::{AssignOp, BinOp};
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use rustc_trait_selection::infer::InferCtxtExt;

/// Functions that always give a value.
const PLAIN: &[&str] = &[
    "as_bytes",
    "as_deref",
    "as_ref",
    "as_slice",
    "as_str",
    "borrow",
    "clone",
    "cloned",
    "cmp",
    "copied",
    "deref",
    "eq",
    "first",
    "from",
    "get",
    "into",
    "is_empty",
    "is_none",
    "is_some",
    "iter",
    "last",
    "len",
    "max",
    "min",
    "ne",
    "to_owned",
    "to_string",
    "to_vec",
];

impl<'tcx> Tr<'tcx> {
    /// Whether what `into_iter` gives of `t` has a trait of `std::iter`.
    fn iterates_as(&self, t: Ty<'tcx>, name: &str) -> bool {
        let tcx = self.tcx;
        let into_iter = tcx.lang_items().into_iter_fn().unwrap();
        let of = tcx.associated_items(tcx.parent(into_iter));
        let iter = of.in_definition_order().find(|i| i.name().as_str() == "IntoIter").unwrap().def_id;
        let projected = Ty::new_projection(tcx, ty::IsRigid::No, iter, [t]);
        let Ok(iter) = tcx.try_normalize_erasing_regions(self.env(), ty::Unnormalized::new_wip(projected)) else {
            return false;
        };
        let core = into_iter.krate;
        let found = tcx.traits(core).iter().copied().find(|&d| tcx.item_name(d).as_str() == name);
        let infer = tcx.infer_ctxt().build(self.env().typing_mode());
        infer.type_implements_trait(found.unwrap(), [iter], self.env().param_env).must_apply_modulo_regions()
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// End the first part of a `zip` where the second one ends, before an item of it is evaluated.
    pub fn end_together(&mut self, a: &mut Pipe<'tcx>, b: &mut Pipe<'tcx>, types: [Ty<'tcx>; 2], span: Span) -> R<()> {
        let by_place =
            |cx: &Self| types.iter().all(|&t| !cx.tr.is_parallel(t) && cx.tr.iterates_as(t, "TrustedRandomAccess"));
        if (self.skips_acting(a) || self.skips_acting(b)) && by_place(self) {
            // They are evaluated with the first pair, so never if there is none.
            return no(span, "a `zip` with skipped items that change something or can panic");
        }
        if !self.items_act(a, true) {
            return Ok(());
        }
        if types.iter().any(|&t| self.tr.is_parallel(t)) {
            a.stages.push(Stage::Together(String::new()));
            return Ok(());
        }
        if !by_place(self) {
            return Ok(());
        }
        self.ends_once(b);
        let Some(count) = self.length(b)? else {
            return no(span, "a `zip` whose first part changes something for each item");
        };
        let left = self.temp("left", "u64", &count);
        a.stages.push(Stage::Together(left));
        Ok(())
    }

    /// Whether an item that is skipped was made by code that changes something or can panic.
    fn skips_acting(&mut self, pipe: &Pipe<'tcx>) -> bool {
        let skip = pipe.stages.iter().rposition(|s| matches!(s, Stage::Skip(_)));
        let mut before = pipe.clone();
        before.stages.truncate(skip.unwrap_or(0));
        skip.is_some() && self.items_act(&before, true)
            || match &pipe.src {
                Src::Zip(a, b) | Src::Chain(a, b) => self.skips_acting(a) || self.skips_acting(b),
                Src::Peek { inner, .. } | Src::Flat(inner, _) => self.skips_acting(inner),
                _ => false,
            }
    }

    /// `eq` of two iterators whose lengths Rust knows compares those first, and evaluates nothing if they
    /// differ. The condition, where that shows.
    pub fn lengths_first(
        &mut self,
        a: &mut Pipe<'tcx>,
        b: &mut Pipe<'tcx>,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<String>> {
        let types = [self.et(args[0]), self.et(args[1])];
        let first = types.iter().all(|&t| self.tr.iterates_as(t, "TrustedLen"))
            || types.iter().any(|&t| self.tr.is_parallel(t));
        if !first || !self.items_act(a, true) && !self.items_act(b, true) {
            return Ok(None);
        }
        self.ends_once(a);
        self.ends_once(b);
        match (self.length(a)?, self.length(b)?) {
            (Some(a), Some(b)) => Ok(Some(format!("{a} == {b}"))),
            _ => no(span, "comparing iterators whose items change something, and whose lengths Rust compares first"),
        }
    }

    /// Give the ends of ranges names if they are computed.
    fn ends_once(&mut self, pipe: &mut Pipe<'tcx>) {
        match &mut pipe.src {
            Src::Range { lo, hi, t, .. } => {
                for end in [lo, hi] {
                    if calls(end) {
                        *end = self.temp("end", t, end);
                    }
                }
            }
            Src::Zip(a, b) => {
                self.ends_once(a);
                self.ends_once(b);
            }
            _ => {}
        }
    }

    /// Whether a closure does something that could end the program. Only plain code can't.
    pub fn closure_can_panic(&mut self, clo: &Clo<'tcx>) -> bool {
        let Clo::Inline { def, .. } = clo else { return true };
        let Ok((thir, _)) = thir_of(self.tr, *def) else { return true };
        let literal = |e: ExprId| matches!(thir[e].kind, ExprKind::Literal { .. });
        thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Index { .. } => true,
            ExprKind::Binary { op: BinOp::Div | BinOp::Rem, rhs, .. }
            | ExprKind::AssignOp { op: AssignOp::DivAssign | AssignOp::RemAssign, rhs, .. } => !literal(*rhs),
            ExprKind::Call { fun, .. } => match thir[*fun].ty.kind() {
                ty::FnDef(def, _) if self.tr.tcx.is_constructor(*def) => false,
                ty::FnDef(def, _) if !def.is_local() => !PLAIN.contains(&self.tr.tcx.item_name(*def).as_str()),
                _ => true,
            },
            _ => false,
        })
    }
}
