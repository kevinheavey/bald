//! `bald_parallel_write::runs::Runs`, a parallel iterator of its own that has Rayon's splits for
//! runs of different lengths. Its items are those of the runs in their order.
use crate::exprs::{Clo, Cx};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    pub fn is_runs(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "bald_parallel_write::runs::Runs")
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn runs_pipe(&mut self, runs: ExprId, offset: ExprId, item: Ty<'tcx>, span: Span) -> R<Pipe<'tcx>> {
        let mut outer = self.pipeline(runs)?;
        let Some(Stage::Map(run, _)) = outer.stages.pop() else { return no(span, "runs of this form") };
        outer.item = self.closure_sig(&run, span)?.0[0];
        let offset = self.closure_of(offset)?;
        if self.closure_acts(&run) || self.closure_acts(&offset) {
            return no(span, "runs from a closure that may do more than give a value");
        }
        // All lengths are checked before anything is taken, as Rust says nothing of the order.
        let mut lent = outer.clone();
        if let Src::Owned { vec } = &outer.src {
            // One in a variable is taken from its end.
            lent.src = Src::Slice { base: vec.clone(), lo: String::new(), hi: String::new(), back: outer.live };
        }
        lent.live = false;
        let whole = matches!(&run, Clo::Item { def, .. } if self.std_name(*def) == "IntoIterator::into_iter");
        if whole && matches!(lent.stages[..], [Stage::Cloned]) {
            lent.stages.clear();
            lent.item = lent.from;
        }
        if !lent.stages.is_empty() || !matches!(lent.src, Src::Slice { .. }) {
            return no(span, "runs that are made from other items");
        }
        let at = self.temp("run", "u64", "0");
        let of = self.tr.tcx.types.usize;
        self.each(lent, Vec::new(), None, "items", span, &mut |cx, x| {
            let len = if whole {
                Some(format!("{x}.len()"))
            } else {
                let inner = cx.flat_inner(&run, x, outer.item, span)?;
                cx.length(&inner)?
            };
            let Some(len) = len else { return no(span, "runs whose lengths are not known") };
            let from = cx.apply(&offset, vec![(at.clone(), of)], span)?;
            let to = cx.apply(&offset, vec![(format!("{at} + 1"), of)], span)?;
            cx.push(format!("rs.check_run({from}, {to}, {len})"));
            cx.push(format!("{at} += 1"));
            Ok(())
        })?;
        let src = Src::Flat(Box::new(outer), Some(run));
        Ok(Pipe { src, stages: Vec::new(), item, from: item, live: false })
    }
}
