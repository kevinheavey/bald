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

/// What the names in a link's options stand for.
pub trait Named {
    /// The section that defines the symbol of this name.
    fn defined(&self, name: &[u8]) -> Option<InputSectionId>;
    /// What a `__start_` or `__stop_` marker of this name selects.
    fn selected(&self, name: &[u8]) -> &[InputSectionId];
}

/// Add the sections that these names keep, whatever refers to them.
pub fn named_roots<N: Named>(names: &[&[u8]], named: &N, roots: &mut Vec<InputSectionId>) {
    for name in names {
        named_root(name, named, roots);
    }
}

fn named_root<N: Named>(name: &[u8], named: &N, roots: &mut Vec<InputSectionId>) {
    if let Some(section) = named.defined(name) {
        roots.push(section);
    }
    // A marker named so (`--defsym a=__start_foo`) keeps its sections.
    roots.extend_from_slice(named.selected(name));
}
