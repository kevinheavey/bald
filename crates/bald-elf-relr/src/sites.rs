//! Sorted views borrow the buffer immutably until encoding finishes.

// Full links and rewrites keep duplicate runs. The literal scan and bitmap insertion
// already consume them without a separate pass over the input.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub(super) struct SortedSites<'a>(&'a [u64]);

impl<'a> SortedSites<'a> {
    #[inline(always)]
    pub(super) fn sort(addrs: &'a mut [u64]) -> Self {
        addrs.sort_unstable();
        Self(addrs)
    }

    #[inline(always)]
    pub(super) fn addresses(self) -> &'a [u64] {
        self.0
    }
}

#[cfg(kani)]
impl<'a> SortedSites<'a> {
    #[cfg(test)]
    pub(super) fn view(sorted: &'a [u64]) -> Self {
        Self(sorted)
    }

    pub(super) fn singleton(site: &'a [u64; 1]) -> Self {
        Self(site)
    }
}
