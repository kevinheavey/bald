//! `aho_corasick`, whose searches Blood's `std` doesn't have: see `AhoCorasick` in `runtime/rs.blood`.
use crate::exprs::Cx;
use crate::iters::Src;
use crate::tr::{R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{Ty, TypeVisitableExt};
use rustc_span::Span;

/// The types. A `BuildError` tells of more nodes than fit in 31 bits, which no memory here holds.
pub fn aho_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "aho_corasick::AhoCorasick" => "rs.AhoCorasick",
        "aho_corasick::Match" => "rs.AhoMatch",
        "aho_corasick::PatternID" => "u64",
        "aho_corasick::BuildError" => "()",
        _ => return None,
    })
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn aho_call(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        Ok(Some(match name {
            "AhoCorasick::new" => {
                let list = self.et(args[0]);
                let of = list.peel_refs().walk().nth(1).and_then(|a| a.as_type());
                let bytes = of.is_some_and(|t| {
                    let seen = t.peel_refs();
                    seen.is_slice() && !t.has_param() || self.tr.adt_is(seen, "Vec")
                });
                if !bytes || !self.tr.adt_is(list.peel_refs(), "Vec") && !list.peel_refs().is_slice() {
                    return no(span, format!("`{name}` of `{list}`"));
                }
                let text = self.val(args[0])?;
                let shown = self.tr.ty(t, span)?;
                format!("{shown}.Ok(rs.AhoCorasick.new({}))", text.trim_start_matches("move "))
            }
            "Match::pattern" => format!("{}.pattern", self.place(args[0])?),
            "Match::start" => format!("{}.start", self.place(args[0])?),
            "Match::end" => format!("{}.end", self.place(args[0])?),
            "PatternID::as_usize" => self.val(args[0])?,
            _ => return Ok(None),
        }))
    }

    pub fn aho_source(&mut self, args: &[ExprId]) -> R<Src<'tcx>> {
        let texts = self.operands(args, |cx, i, e| if i == 0 { cx.place(e) } else { cx.view(e) })?;
        let bytes = self.temp("bytes", "[u8]", &texts[1]);
        let search = self.temp("search", "rs.AhoSearch", "rs.AhoSearch { at: 0, node: 0, i: 0 }");
        Ok(Src::Local { call: format!("rs.AhoCorasick.next_overlapping(mut {search}, {}, {bytes})", texts[0]) })
    }
}
