//! Which library a name comes from. A weak export is only a default: ld
//! resolves a name to a later library's strong export in preference, where
//! dyld would otherwise coalesce to the first library's copy.

/// The library of each name so far.
pub trait Providers<N> {
    /// Whether some library has the name.
    fn has(&mut self, name: N) -> bool;
    fn set(&mut self, name: N, library: usize);
    /// Remember that the library of this name has it weak.
    fn mark(&mut self, name: N);
    /// Forget that. Returns whether it was so.
    fn unmark(&mut self, name: N) -> bool;
}

/// Count an export of the next library in the order of lookup.
#[inline]
pub fn offer<N: Copy, P: Providers<N>>(providers: &mut P, name: N, library: usize, weak: bool) {
    if !providers.has(name) {
        providers.set(name, library);
        if weak {
            providers.mark(name);
        }
    } else if !weak && providers.unmark(name) {
        providers.set(name, library);
    }
}
