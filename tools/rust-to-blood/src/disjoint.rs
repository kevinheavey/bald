//! `let [a, b] = list.get_disjoint_mut([i, j]).unwrap();`: `a` is the item itself, and `b` is taken
//! out for as long as both are there, as Blood lends no two items of a list at once.
use crate::exprs::Cx;
use crate::host::Dropped;
use crate::tr::{R, no};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};

impl<'tcx> Cx<'_, 'tcx> {
    pub fn bind_disjoint(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Array { prefix, slice: None, suffix } = &pat.kind else { return Ok(false) };
        let ([first, second], []) = (&prefix[..], &suffix[..]) else { return Ok(false) };
        let Some((name, args)) = self.lookup_call(init) else { return Ok(false) };
        let message = match name.as_str() {
            "Result::expect" => match &self.thir[crate::exprs::inner(&self.thir, args[1])].kind {
                ExprKind::Literal { .. } => self.view(args[1])?.trim_matches('"').to_owned(),
                _ => return Ok(false),
            },
            "Result::unwrap" => "called `Result::unwrap()` on an `Err` value".to_owned(),
            _ => return Ok(false),
        };
        let Some((name, args)) = self.lookup_call(args[0]) else { return Ok(false) };
        if name != "slice::get_disjoint_mut" {
            return Ok(false);
        }
        let span = self.span(init);
        let ExprKind::Array { fields } = &self.thir.clone()[self.peel(args[1])].kind else { return Ok(false) };
        let item = self.et(args[0]).peel_refs().builtin_index().unwrap();
        if fields.iter().any(|&e| self.et(e) != self.tr.tcx.types.usize) {
            return Ok(false);
        }
        if self.tr.holds_view(item) || self.tr.dropped(item) != Dropped::Never || self.tr.carries(item) {
            return no(span, format!("two items of a list of `{item}`"));
        }
        let list = self.mut_place(args[0])?;
        let list = self.settled_place(&list)?;
        if !self.is_path(&list) {
            return no(span, "two items of a list that is not a variable");
        }
        let mut at = Vec::new();
        for text in self.operands(fields, |cx, _, e| cx.val(e))? {
            let name = self.temp("at", "u64", &text);
            self.fixed.insert(name.clone());
            at.push(name);
        }
        let (i, j) = (&at[0], &at[1]);
        self.push(format!(
            "if {i} >= {list}.len() || {j} >= {list}.len() {{ rs.panic<()>(\"{message}: IndexOutOfBounds\") }}"
        ));
        self.push(format!("if {i} == {j} {{ rs.panic<()>(\"{message}: OverlappingIndices\") }}"));
        let shown = self.tr.ty(item, span)?;
        let place = format!("{list}[{j}]");
        let value = if self.tr.is_copy(item) {
            place.clone()
        } else {
            let empty = self.default_of(item, span)?;
            format!("std.mem.replace(mut {place}, {empty})")
        };
        let hint = second.simple_ident().map_or("other".to_owned(), |s| s.to_string());
        let other = self.temp(&hint, &shown, &value);
        self.keep_lent(format!("{place} = {}", self.passed(&other, item)));
        self.bind(first, &format!("{list}[{i}]"), first.ty)?;
        self.bind(second, &other, second.ty)?;
        Ok(true)
    }
}
