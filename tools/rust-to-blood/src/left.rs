//! What a pattern leaves in a value that it does not match.
//!
//! Rust takes the parts out of a value only when the pattern matches, and Blood's `match move value`
//! takes all of it whatever comes. So an arm that takes nothing puts the value back where Rust can
//! still use it.
use crate::exprs::Cx;
use crate::order::root;
use crate::pats::{Subject, arm};
use crate::tr::{R, no};
use rustc_middle::thir::{ArmId, ExprId, ExprKind, Pat, PatKind};
use rustc_span::Span;

/// The arms of a `match` and those that look at what they leave.
pub type Split = (Vec<ArmId>, Vec<ArmId>);

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether Rust uses what `e` names after a pattern did not match it. `taken` is code that runs
    /// only when it did.
    pub fn is_left(&self, e: ExprId, taken: &[Span]) -> bool {
        let Some(var) = root(&self.thir, e).filter(|_| self.is_place(self.peel(e))) else { return false };
        let (at, made) = (self.thir[e].span.source_callsite(), self.tr.tcx.hir_span(var));
        self.thir.exprs.iter().any(|other| {
            let span = other.span.source_callsite();
            match other.kind {
                ExprKind::VarRef { id } if id.0 == var => {
                    span.lo() >= at.hi() && !taken.iter().any(|t| t.source_callsite().contains(span))
                }
                // The next turn looks at it.
                ExprKind::Loop { .. } => span.contains(at) && !span.contains(made),
                _ => false,
            }
        })
    }

    /// The pattern of an arm that takes nothing out of `head`, and the statement that puts it back.
    pub fn put_back_left(&mut self, head: &str, e: ExprId) -> R<Option<(String, String)>> {
        let span = self.span(e);
        let Some(place) = head.strip_prefix("move ").filter(|p| self.is_path(p)).map(str::to_owned) else {
            return no(span, "using a value after a pattern that takes a part of it and does not match");
        };
        if self.tr.dropped(self.et(e)) != crate::host::Dropped::Never {
            return no(span, "using a value that must be dropped after a pattern that does not match it");
        }
        let rest = self.fresh("rest");
        Ok(Some((rest.clone(), format!("{place} = move {rest}"))))
    }

    /// The arms of a `match` that takes parts out, if some must come second, in a
    /// `match` of their own: those that take nothing while Rust still uses the value.
    pub fn split_arms(&self, scrutinee: ExprId, arms: &[ArmId]) -> R<Option<Split>> {
        let thir = &self.thir;
        let takes = |a: ArmId| self.moves(&thir[a].pattern);
        let left = |a: ArmId| {
            let others: Vec<Span> = arms.iter().filter(|&&b| b != a).map(|&b| thir[b].span).collect();
            !takes(a) && self.is_left(scrutinee, &others)
        };
        // Blood lets an arm with a guard take a part only if no other arm does.
        let guarded = arms.iter().position(|&a| takes(a) && thir[a].guard.is_some());
        if let Some(at) = guarded.filter(|_| arms.iter().filter(|&&a| takes(a)).count() > 1)
            && self.is_place(self.peel(scrutinee))
        {
            let at = if arms[..at].iter().any(|&a| takes(a)) { at } else { at + 1 };
            return Ok(Some((arms[..at].to_vec(), arms[at..].to_vec())));
        }
        let Some(first) = arms.iter().position(|&a| left(a)) else { return Ok(None) };
        let (mut head, mut tail) = (arms[..first].to_vec(), Vec::new());
        for &a in &arms[first..] {
            if !takes(a) {
                tail.push(a);
                continue;
            }
            // It can come first only if no arm before it matches the same.
            let apart = tail.iter().all(|&b: &ArmId| match (variants(&thir[a].pattern), variants(&thir[b].pattern)) {
                (Some(a), Some(b)) => a.iter().all(|v| !b.contains(v)),
                _ => false,
            });
            if !apart {
                return no(thir[a].span, "an arm that takes a part of a value after one that uses the value");
            }
            head.push(a);
        }
        Ok((!head.is_empty()).then_some((head, tail)))
    }

    /// The last arm of a `match move`, in which the arms that take nothing are for what it leaves.
    pub fn left_arm(
        &mut self,
        subject: &Subject<'tcx>,
        (e, scrutinee): (ExprId, ExprId),
        tail: &[ArmId],
        discard: bool,
    ) -> R<String> {
        let Subject::Value(head) = subject else { return no(self.span(e), "this `match`") };
        let (rest, back) = self.put_back_left(head, scrutinee)?.unwrap();
        let thir = self.thir.clone();
        let mut lines = if let [only] = tail
            && thir[*only].guard.is_none()
            && matches!(thir[*only].pattern.kind, PatKind::Wild)
        {
            self.body(thir[*only].body, discard)?
        } else {
            let (mut lines, text) = self.buffer(|cx| cx.match_arms(e, scrutinee, tail, true, discard))?;
            if !text.is_empty() {
                lines.push(text);
            }
            lines
        };
        lines.insert(0, back);
        Ok(arm(&rest, lines, !discard))
    }
}

/// The variants that a pattern without more tests names.
fn variants(pat: &Pat<'_>) -> Option<Vec<rustc_abi::VariantIdx>> {
    match &pat.kind {
        PatKind::Variant { variant_index, .. } => Some(vec![*variant_index]),
        PatKind::Or { pats } => pats.iter().map(variants).collect::<Option<Vec<_>>>().map(|v| v.concat()),
        _ => None,
    }
}
