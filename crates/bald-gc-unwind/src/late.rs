//! The last marking of a link, once all names are bound.

use super::ArmedFdeGroup;
use super::conditional::{Passes, fixpoint};
use super::roots::{Roots, mark_roots};
use bald_input_types::InputSectionId;

/// Marks of a link whose kept metadata can name sections.
pub trait Late: Passes {
    /// Mark what kept metadata names. Returns what that newly marks.
    fn mark_named(&mut self) -> Vec<InputSectionId>;
}

/// Mark the `roots` that only all names give, and finish as [`mark_late`]
/// does. `changed` says whether there is more to follow than these.
pub fn finish_marks<M: Late + Roots>(
    mut marks: M,
    roots: &[InputSectionId],
    groups: &[ArmedFdeGroup],
    shared: usize,
    mut worklist: Vec<InputSectionId>,
    changed: bool,
    metadata: bool,
) -> M {
    let before = worklist.len();
    mark_roots(roots, &mut worklist, &mut marks);
    let changed = changed || worklist.len() > before;
    mark_late(marks, groups, shared, worklist, changed, metadata)
}

/// Follow the edges of the late roots and what else is in `worklist`, if
/// `roots` says that there is any, then the sections that kept metadata
/// names, until it names no other. See [`fixpoint`] for the groups. Returns
/// the marks.
fn mark_late<M: Late>(
    mut marks: M,
    groups: &[ArmedFdeGroup],
    shared: usize,
    worklist: Vec<InputSectionId>,
    roots: bool,
    metadata: bool,
) -> M {
    if roots {
        marks = settle(marks, groups, shared, worklist);
    }
    if metadata {
        loop {
            let named = marks.mark_named();
            if named.is_empty() {
                break;
            }
            marks = settle(marks, groups, shared, named);
        }
    }
    marks
}

/// Follow all edges of the marked sections in `worklist`.
fn settle<M: Late>(mut marks: M, groups: &[ArmedFdeGroup], shared: usize, worklist: Vec<InputSectionId>) -> M {
    marks.drain(worklist);
    fixpoint(marks, groups, shared)
}
