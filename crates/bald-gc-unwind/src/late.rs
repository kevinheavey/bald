//! The last marking of a link, once all names are bound.

/// The steps of [`mark_late`].
pub trait Late {
    /// Follow all edges of the sections that are marked but not followed.
    fn settle(&mut self);
    /// Mark what kept metadata names. Returns whether that marked anything.
    fn metadata(&mut self) -> bool;
}

/// Follow the late roots, if there are any, then the sections that kept
/// metadata names, until it names no other.
pub fn mark_late<L: Late>(late: &mut L, roots: bool, metadata: bool) {
    if roots {
        late.settle();
    }
    if metadata {
        while late.metadata() {
            late.settle();
        }
    }
}
