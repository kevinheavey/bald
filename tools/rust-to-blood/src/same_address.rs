//! Comparisons of addresses that only save time.
//!
//! Blood shows no address, and small values are passed as copies. So `ptr::eq` is refused, unless
//! the answer is the same without it.
use crate::exprs::Cx;
use crate::tr::Tr;
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind, LogicalOp};
use rustc_middle::ty;
use rustc_span::Span;

/// Statements that return early what the rest of the function finds too, with that function.
const SHORTCUTS: &[(&str, &str)] = &[
    // The same type of the same list: each step compares a group with itself.
    ("types::InputTypes::equivalent", "if std::ptr::eq(self, other) && index == other_index { return true; }"),
];

impl Tr<'_> {
    fn source(&self, span: Span) -> String {
        let text = self.tcx.sess.source_map().span_to_snippet(span).unwrap_or_default();
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}

impl Cx<'_, '_> {
    /// What a pointer is made from.
    fn taken_address(&self, e: ExprId) -> ExprId {
        let e = self.uncoerced(e);
        match &self.thir[e].kind {
            ExprKind::RawBorrow { arg, .. } => self.taken_address(*arg),
            _ => e,
        }
    }

    /// The operands of `ptr::eq`, as they are written.
    fn compared_addresses(&self, e: ExprId) -> Option<[String; 2]> {
        let (name, args) = self.lookup_call(e)?;
        let [a, b] = args[..] else { return None };
        (name == "ptr::eq").then(|| [a, b].map(|e| self.tr.source(self.thir[self.taken_address(e)].span)))
    }

    /// `a == b` for `ptr::eq(a, b) || a == b`, where that compares bytes.
    pub fn without_address(&self, e: ExprId) -> ExprId {
        let e = self.peel(e);
        let ExprKind::LogicalOp { op: LogicalOp::Or, lhs, rhs } = &self.thir[e].kind else { return e };
        let Some(places) = self.compared_addresses(*lhs) else { return e };
        let sides = match &self.thir[self.peel(*rhs)].kind {
            ExprKind::Binary { op: BinOp::Eq, lhs, rhs } => [*lhs, *rhs],
            ExprKind::Call { args, .. } if self.lookup_call(*rhs).is_some_and(|c| c.0 == "PartialEq::eq") => {
                [args[0], args[1]]
            }
            _ => return e,
        };
        let bytes = sides.iter().all(|&s| {
            let t = self.et(s).peel_refs();
            t.is_str() || t.is_slice() && matches!(t.builtin_index().unwrap().kind(), ty::Uint(_))
        });
        let texts = sides.map(|s| self.tr.source(self.thir[self.taken_address(s)].span));
        let texts = texts.map(|t| t.trim_start_matches('*').to_owned());
        let [a, b] = places.map(|t| t.trim_start_matches('*').to_owned());
        let named = |t: &String| t.chars().all(|c| c.is_alphanumeric() || "_.[]".contains(c));
        let same = texts == [a.clone(), b.clone()] || texts == [b, a];
        if bytes && same && texts.iter().all(named) { *rhs } else { e }
    }

    /// Whether this statement of a listed function can be left out.
    pub fn is_shortcut(&self, e: ExprId) -> bool {
        let ExprKind::If { cond, else_opt: None, .. } = &self.thir[e].kind else { return false };
        let ExprKind::LogicalOp { op: LogicalOp::And, lhs, .. } = &self.thir[self.peel(*cond)].kind else {
            return false;
        };
        if self.compared_addresses(*lhs).is_none() {
            return false;
        }
        let ExprKind::Call { args, .. } = &self.thir[self.peel(*lhs)].kind else { return false };
        let ExprKind::VarRef { id } = &self.thir[self.taken_address(args[0])].kind else { return false };
        let path = self.tr.path(id.0.owner.def_id.to_def_id());
        let text = self.tr.source(self.thir[e].span);
        SHORTCUTS.iter().any(|(of, known)| path.ends_with(of) && text == *known)
    }
}
