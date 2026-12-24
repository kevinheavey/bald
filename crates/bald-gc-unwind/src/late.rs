//! The last marking of a link, once all names are bound.

use super::ArmedFdeGroup;
use super::conditional::{Passes, fixpoint};
use bald_input_types::InputSectionId;

/// Marks of a link whose kept metadata can name sections.
pub trait Late: Passes {
    /// Mark what kept metadata names. Returns what that newly marks.
    fn mark_named(&mut self) -> Vec<InputSectionId>;
}

/// Follow the edges of the late roots and what else is in `worklist`, if
/// `roots` says that there is any, then the sections that kept metadata
/// names, until it names no other. See [`fixpoint`] for the groups. Returns
/// the marks.
pub fn mark_late<M: Late>(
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
