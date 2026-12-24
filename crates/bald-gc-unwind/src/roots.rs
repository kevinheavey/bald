//! The sections that a link keeps whatever refers to them.

use bald_input_types::InputSectionId;

/// What [`mark_roots`] asks and does.
pub trait Roots {
    /// Whether the link keeps this section.
    fn is_root(&self, section: InputSectionId) -> bool;
    /// Mark a root. Returns whether it is newly marked.
    fn mark(&mut self, section: InputSectionId) -> bool;
}

/// Mark the roots among these sections, and list what is newly marked.
pub fn mark_roots<R: Roots>(sections: &[InputSectionId], worklist: &mut Vec<InputSectionId>, roots: &mut R) {
    for &section in sections {
        if roots.is_root(section) && roots.mark(section) {
            worklist.push(section);
        }
    }
}
