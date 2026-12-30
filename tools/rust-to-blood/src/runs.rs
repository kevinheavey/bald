//! `bald_parallel_write::runs::Runs`, a parallel iterator of its own that has Rayon's splits for
//! runs of different lengths. Its items are those of the runs in their order.
use crate::exprs::{Clo, Cx};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::{Span, Symbol};
use std::rc::Rc;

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
        // Each length is checked before the items of its run are taken. Which run is the first to be
        // wrong is all that Rust leaves open.
        let at = self.temp("run", "u64", "0");
        let runs = Clo::Runs { run: Rc::new(run), offset: Rc::new(offset), at };
        let src = Src::Flat(Box::new(outer), Some(runs));
        Ok(Pipe { src, stages: Vec::new(), item, from: item, live: false })
    }

    /// The iterator over one of the runs.
    pub fn checked_run(
        &mut self,
        (run, offset, at): (&Clo<'tcx>, &Clo<'tcx>, &str),
        item: String,
        t: Ty<'tcx>,
        span: Span,
    ) -> R<Pipe<'tcx>> {
        let inner = self.flat_inner(run, item, t, span)?;
        let of = self.closure_sig(run, span)?.1;
        let len = match self.length(&inner)? {
            Some(len) => len,
            None => match self.own_length(&inner, of, span)? {
                Some(len) => len,
                None => return no(span, "runs whose lengths are not known"),
            },
        };
        let of = self.tr.tcx.types.usize;
        let from = self.apply(offset, vec![(at.to_owned(), of)], span)?;
        let to = self.apply(offset, vec![(format!("{at} + 1"), of)], span)?;
        self.push(format!("rs.check_run({from}, {to}, {len})"));
        self.push(format!("{at} += 1"));
        Ok(inner)
    }

    /// What `len` gives for an iterator that a crate wrote: its own, or Rust's by its `size_hint`.
    pub fn own_length(&mut self, pipe: &Pipe<'tcx>, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Src::Local { call } = &pipe.src else { return Ok(None) };
        let place = call.split_once("(mut ").and_then(|c| c.1.strip_suffix(')')).filter(|p| self.is_path(p));
        let (Some(place), true, true) = (place, pipe.stages.is_empty(), t.is_adt()) else { return Ok(None) };
        let place = place.to_owned();
        self.stated_length(&place, t, span)
    }

    /// The same for the iterator at a place.
    pub fn stated_length(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let tcx = self.tr.tcx;
        let method = |of: Symbol, name: &str| {
            let of = tcx
                .get_diagnostic_item(of)
                .or_else(|| tcx.all_traits_including_private().find(|&d| tcx.item_name(d) == of))?;
            tcx.associated_items(of).in_definition_order().find(|i| i.name().as_str() == name).map(|i| i.def_id)
        };
        let methods =
            [method(Symbol::intern("ExactSizeIterator"), "len"), method(rustc_span::sym::Iterator, "size_hint")];
        for (i, def) in methods.into_iter().enumerate() {
            let Some(def) = def else { return Ok(None) };
            let Ok((found, args)) = self.resolve(def, tcx.mk_args(&[t.into()]), span) else { return Ok(None) };
            if !found.is_local() {
                continue;
            }
            let name = self.tr.lone_instance(found, args, span)?;
            self.calls.insert(name.clone());
            let text = format!("{name}({place})");
            return Ok(Some(if i == 0 {
                self.temp("len", "u64", &text)
            } else {
                self.temp("len", "u64", &format!("rs.exact_len({text})"))
            }));
        }
        Ok(None)
    }
}
