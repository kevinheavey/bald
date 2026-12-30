//! Which library a name comes from. A weak export is only a default: ld
//! resolves a name to a later library's strong export in preference, where
//! dyld would otherwise coalesce to the first library's copy.

/// The library of each name so far.
pub trait Providers<N, L> {
    /// Whether some library has the name.
    fn has(&mut self, name: N) -> bool;
    fn set(&mut self, name: N, library: L);
    /// Remember that the library of this name has it weak.
    fn mark(&mut self, name: N);
    fn is_marked(&self, name: N) -> bool;
    /// Forget that. Returns whether it was so.
    fn unmark(&mut self, name: N) -> bool;
}

/// Count an export of the next library in the order of lookup.
#[inline]
pub fn offer<N: Copy, L, P: Providers<N, L>>(providers: &mut P, name: N, library: L, weak: bool) {
    if !providers.has(name) {
        providers.set(name, library);
        if weak {
            providers.mark(name);
        }
    } else if !weak && providers.unmark(name) {
        providers.set(name, library);
    }
}

/// Count an export of the program that loads the image, after all libraries.
/// It is searched before these, and a strong export of theirs comes before a
/// weak one of it too.
pub fn offer_loader<N: Copy, L, P: Providers<N, L>>(providers: &mut P, name: N, loader: L, weak: bool) {
    if !weak || !providers.has(name) || providers.is_marked(name) {
        providers.set(name, loader);
    }
}
