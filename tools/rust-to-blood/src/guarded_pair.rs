//! An arm with a guard in a `match` that takes its subject apart, and the arm after it for the same variant.
//! Blood takes no guard where an arm moves a part out, so both are one arm with an `if`.
use crate::exprs::Cx;
use crate::pats::irrefutable;
use rustc_hir::HirId;
use rustc_middle::thir::{Arm, Pat, PatKind};

/// The name that a part gets, and how it is bound; `None` if it gets none.
fn bound(pat: &Pat<'_>) -> Option<Option<(HirId, rustc_hir::BindingMode)>> {
    match &pat.kind {
        PatKind::Binding { var, mode, subpattern: None, .. } => Some(Some((var.0, *mode))),
        PatKind::Wild => Some(None),
        _ => None,
    }
}

fn behind<'a, 'tcx>(mut pat: &'a Pat<'tcx>) -> &'a Pat<'tcx> {
    while let PatKind::Deref { subpattern, .. } = &pat.kind {
        pat = subpattern;
    }
    pat
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether arm `i` and the one after it are such a pair, and which names of the second are which of the first.
    pub fn guarded_pair(&self, list: &[(&Pat<'tcx>, &Arm<'tcx>)], i: usize) -> Option<Vec<(HirId, HirId)>> {
        let ((first, a), (second, b)) = (list[i], list.get(i + 1)?);
        // Only where some other arm moves a part.
        let moves = |pat: &Pat<'tcx>| {
            let mut found = false;
            pat.walk_always(|p| {
                if let PatKind::Binding { ty, .. } = &p.kind {
                    found |= !self.tr.is_copy(ty.peel_refs());
                }
            });
            found
        };
        if a.guard.is_none() || b.guard.is_some() || !list.iter().any(|(p, _)| moves(p)) {
            return None;
        }
        let (first, second) = (behind(first), behind(second));
        let (
            PatKind::Variant { variant_index: one, subpatterns: ours, .. },
            PatKind::Variant { variant_index: two, subpatterns: theirs, .. },
        ) = (&first.kind, &second.kind)
        else {
            return None;
        };
        if one != two || !irrefutable_parts(theirs.iter().map(|p| &p.pattern)) {
            return None;
        }
        let mut names = Vec::new();
        for part in ours {
            bound(&part.pattern)?;
        }
        for part in theirs {
            let Some((var, mode)) = bound(&part.pattern)? else { continue };
            let ours = ours.iter().find(|p| p.field == part.field)?;
            let (from, how) = bound(&ours.pattern)??;
            if how != mode {
                return None;
            }
            names.push((from, var));
        }
        Some(names)
    }
}

fn irrefutable_parts<'a, 'tcx: 'a>(mut parts: impl Iterator<Item = &'a Pat<'tcx>>) -> bool {
    parts.all(irrefutable)
}
