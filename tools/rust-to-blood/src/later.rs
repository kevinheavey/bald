//! `a.unwrap_or(b)` and the like, where Blood's `match` would need `b` first.
use crate::exprs::{Cx, is_literal};
use crate::tr::R;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::Ty;

impl<'tcx> Cx<'_, 'tcx> {
    /// The value of `e`, which Rust evaluates after `subject`. If both do something, a variable
    /// holds the subject.
    pub fn after(&mut self, subject: &mut String, t: Ty<'tcx>, e: ExprId) -> R<String> {
        let (lines, other) = self.buffer(|cx| cx.val(e))?;
        let given = other.strip_prefix("move ").unwrap_or(&other);
        let still = lines.is_empty() && (is_literal(given) || self.is_path(given) || quiet(given));
        if !still && !self.is_path(subject) && !quiet(subject) {
            *subject = self.hold(subject, t, "found", self.span(e))?;
        }
        self.out.extend(lines);
        Ok(other)
    }
}

/// Whether a value only looks at what it is made from.
fn quiet(text: &str) -> bool {
    let known = |name: &str| {
        let method = [".len", ".clone", ".Some", ".Ok", ".Err"].iter().any(|m| name.ends_with(m));
        let looks = ["rs.", "std.Map.", "std.Set.", "std.BTreeMap.", "std.slice.", "std.text."];
        name.is_empty() || method || looks.iter().any(|m| name.starts_with(m))
    };
    let part = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '.');
    !["mut ", "move ", "?", "panic"].iter().any(|word| text.contains(word))
        && text.match_indices('(').all(|(at, _)| known(text[..at].rsplit(|c| !part(c)).next().unwrap_or("")))
}
