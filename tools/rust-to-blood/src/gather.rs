//! `collect` into a type of the translated crates, which is a call of its `from_iter`.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// `e` is the call of `collect` and `iter` what it is called on.
    pub fn gathered(&mut self, e: ExprId, iter: ExprId, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if !matches!(t.kind(), ty::Adt(def, _) if def.did().is_local()) {
            return Ok(None);
        }
        let ExprKind::Call { fun, .. } = &self.thir[self.peel(e)].kind else { return Ok(None) };
        let ty::FnDef(collect, generic) = *self.et(*fun).kind() else { return Ok(None) };
        let generic = generic.no_bound_vars().unwrap();
        // `B: FromIterator<Self::Item>`, or `C: FromParallelIterator<Self::Item>`.
        let tcx = self.tr.tcx;
        let bound = tcx.clauses_of(collect).instantiate(tcx, generic).clauses.into_iter().find_map(|p| {
            let of = p.skip_norm_wip().as_trait_clause()?.no_bound_vars()?.trait_ref;
            let name = tcx.item_name(of.def_id);
            (of.self_ty() == t && matches!(name.as_str(), "FromIterator" | "FromParallelIterator")).then_some(of)
        });
        let Some(of) = bound else { return no(span, format!("collecting into `{t}`")) };
        let of = tcx.normalize_erasing_regions(self.tr.env(), ty::Unnormalized::new_wip(of));
        let make = tcx.associated_item_def_ids(of.def_id)[0];
        let given = self.et(iter);
        let args = tcx.mk_args_from_iter(of.args.iter().chain([given.into()]));
        let (def, args) = self.resolve(make, args, span)?;
        self.call_local(def, args, &[iter], span).map(Some)
    }
}
