//! `aho_corasick::packed::Searcher`: a search for many texts at once.
//!
//! Blood's `std` has no such search. `rs.Searcher` tries every text at every place, and so finds
//! the same one: at the first place where any is, the first of those that were given.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// The types, which need no arguments.
pub fn searcher_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "aho_corasick::packed::Searcher" => "rs.Searcher",
        "aho_corasick::Match" => "rs.SearcherMatch",
        "aho_corasick::PatternID" => "u64",
        _ => return None,
    })
}

impl<'tcx> Cx<'_, 'tcx> {
    /// What a slice, an array or a `Vec` has.
    fn list_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match t.kind() {
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") => Some(args.type_at(0)),
            _ => t.builtin_index(),
        }
    }

    /// Calls of `aho_corasick`.
    pub fn searcher_call(&mut self, path: &str, args: &[ExprId], span: Span) -> R<String> {
        let method = path.rsplit("::").next().unwrap();
        let of = |cx: &Self, i: usize| cx.et(args[i]).peel_refs();
        let is = |cx: &Self, name: &str| !args.is_empty() && cx.tr.adt_is(of(cx, 0), name);
        Ok(match method {
            "new" if path.contains("::Searcher::") => {
                // Only a list of byte slices is one for Blood without a copy.
                let texts = of(self, 0);
                let item = self.list_of(texts);
                let u8s = |t: Ty<'tcx>| t.builtin_index() == Some(self.tr.tcx.types.u8);
                if !item.is_some_and(|t| t.is_ref() && u8s(t.peel_refs())) {
                    return no(span, format!("`{path}` of a `{texts}`"));
                }
                format!("rs.Searcher.new({})", self.view(args[0])?)
            }
            "find" if is(self, "Searcher") => {
                if self.list_of(of(self, 1)).is_none() {
                    return no(span, format!("`{path}` in a `{}`", of(self, 1)));
                }
                let given = self.operands(args, |cx, i, e| if i == 0 { cx.place(e) } else { cx.view(e) })?;
                format!("rs.Searcher.find({}, {})", given[0], given[1])
            }
            "memory_usage" if is(self, "Searcher") => format!("rs.Searcher.memory_usage({})", self.place(args[0])?),
            "pattern" | "start" | "end" if is(self, "Match") => {
                format!("rs.SearcherMatch.{method}({})", self.place(args[0])?)
            }
            "as_usize" if is(self, "PatternID") => self.val(args[0])?,
            _ => return no(span, format!("`{path}`")),
        })
    }
}
