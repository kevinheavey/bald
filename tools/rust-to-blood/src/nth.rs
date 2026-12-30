//! `list.select_nth_unstable(k).1`, for which Blood has only a sort.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_middle::thir::{Expr, ExprId, ExprKind};

impl Cx<'_, '_> {
    /// The item that would be at `k` if the list were sorted. The order of the others is
    /// Rust's own affair, so nothing may read the list afterwards.
    pub fn nth_item(&mut self, call: ExprId, field: usize) -> R<Option<String>> {
        let Some((_, args)) = self.lookup_call(call).filter(|(name, _)| name == "slice::select_nth_unstable") else {
            return Ok(None);
        };
        let span = self.span(call);
        // The list itself, in a variable.
        let own = crate::order::root(&self.thir, args[0]).is_some_and(|var| {
            let is = |e: &Expr<'_>| matches!(&e.kind, ExprKind::VarRef { id } if id.0 == var) && !e.ty.is_ref();
            self.thir.exprs.iter().any(is) && !self.is_used_after(var, span)
        });
        let looped = self.thir.exprs.iter().any(|e| matches!(e.kind, ExprKind::Loop { .. }) && e.span.contains(span));
        let of = self.et(args[0]).peel_refs().builtin_index();
        let Some(of) = of.filter(|t| field == 1 && own && !looped && self.tr.exact(*t)) else {
            return no(span, "`slice::select_nth_unstable` of a list that is used again");
        };
        let texts = self.operands(&args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.val(e) })?;
        let k = self.temp("k", "u64", &texts[1]);
        let shown = self.tr.ty(of, span)?;
        let order = self.order(of, "a", "b", span)?;
        self.push(format!(
            "std.slice.sort_unstable_by(mut {}, {{ (a: {shown}, b: {shown}) -> Ordering => {order} }})",
            texts[0]
        ));
        Ok(Some(format!("{}[{k}]", texts[0])))
    }
}
