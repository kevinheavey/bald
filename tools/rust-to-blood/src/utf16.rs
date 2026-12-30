//! UTF-16, by Blood's `std.utf16`.
use crate::exprs::{Clo, Cx};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// `char::decode_utf16(units).collect::<Result<String, _>>()`
    pub fn decoded(&mut self, e: ExprId, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some((name, args)) = self.lookup_call(e) else { return Ok(None) };
        if !name.ends_with("decode_utf16") {
            return Ok(None);
        }
        let text = matches!(t.kind(), ty::Adt(_, of) if self.tr.adt_is(t, "Result") && self.tr.adt_is(of.type_at(0), "String"));
        if !text {
            return no(span, format!("`decode_utf16` collected into `{t}`"));
        }
        let pipe = self.into_pipe(args[0])?;
        if !self.all_at_once(&pipe) {
            return no(span, "`decode_utf16` of an iterator that may act, or fail after a wrong unit");
        }
        let units = self.collected(pipe, span)?;
        Ok(Some(format!("rs.decode_utf16({units})")))
    }

    /// Whether nobody can tell that all items were made though only the first ones are used.
    fn all_at_once(&self, pipe: &Pipe<'tcx>) -> bool {
        !pipe.live
            && matches!(pipe.src, Src::Slice { .. } | Src::Pieces { .. })
            && pipe.stages.iter().all(|stage| match stage {
                Stage::Array(..) | Stage::Cloned | Stage::Lent => true,
                Stage::Map(Clo::Item { def, .. }, _) => {
                    let name = self.std_name(*def);
                    !def.is_local() && ["from_le_bytes", "from_be_bytes"].iter().any(|n| name.ends_with(n))
                }
                _ => false,
            })
    }
}
