//! `crc32fast`. A `Hasher` is its value so far, as `std.hash.crc32_from` takes it.
use crate::exprs::Cx;
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::ExprId;
use rustc_span::Span;

impl Cx<'_, '_> {
    /// `combine` needs the number of bytes too, and is refused.
    pub fn crc_call(&mut self, path: &str, args: &[ExprId], span: Span) -> R<String> {
        Ok(match path {
            "crc32fast::hash" => format!("std.hash.crc32({})", self.view(args[0])?),
            "crc32fast::Hasher::new" => "0".into(),
            "crc32fast::Hasher::new_with_initial" | "crc32fast::Hasher::finalize" => self.val(args[0])?,
            "crc32fast::Hasher::update" => {
                let texts = self.operands(args, |cx, i, e| if i == 0 { cx.mut_place(e) } else { cx.view(e) })?;
                self.push(format!("{0} = std.hash.crc32_from({0}, {1})", texts[0], unsuffixed(&texts[1])));
                "()".into()
            }
            _ => return no(span, format!("`{path}`")),
        })
    }
}
