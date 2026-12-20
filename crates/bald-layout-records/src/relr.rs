//! Carry only the fitting pass's RELR words across the layout/output boundary.
use bald_elf_types::Arch;

/// Derive the width once for both planning and settlement. Only the
/// target's four- and eight-byte widths can reach the size calculation.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct EntrySize(u64);

impl EntrySize {
    #[inline]
    pub const fn of(arch: Arch) -> Self {
        Self(arch.word_size())
    }

    #[inline]
    pub const fn bytes(self) -> u64 {
        self.0
    }
}

/// A section reservation and the encoding for this placement.
pub struct ReservedTable<T> {
    pub bytes: u64,
    pub words: T,
}

/// The current words fit their reservation and all other sizes settled.
/// No mutable view escapes between this decision and emission.
///
/// ```compile_fail
/// use bald_layout_records::relr::SettledTable;
/// let table = SettledTable(vec![0x1000_u64]);
/// ```
#[repr(transparent)]
pub struct SettledTable<T>(T);

const _: () = {
    assert!(size_of::<Option<SettledTable<Vec<u64>>>>() == size_of::<Option<Vec<u64>>>());
    assert!(size_of::<Option<SettledTable<&[u64]>>>() == size_of::<Option<&[u64]>>());
};

impl SettledTable<Vec<u64>> {
    #[inline]
    pub fn as_view(&self) -> SettledTable<&[u64]> {
        SettledTable(&self.0)
    }
}

impl<'a> SettledTable<&'a [u64]> {
    #[inline]
    pub fn words(self) -> &'a [u64] {
        self.0
    }
}

/// A retry carries only the reservation in the size hint. Even an unchanged
/// word count says nothing about which sites the next layout will relocate.
pub enum RelrPass<T> {
    Retry,
    Ready(Option<SettledTable<T>>),
}

/// Update the next reservation and move the current table to output only
/// when this pass is final. An absent section differs from an empty one.
#[inline]
pub fn settle<T: AsRef<[u64]>>(
    hint: &mut u64,
    table: Option<ReservedTable<T>>,
    size: EntrySize,
    other_sizes_fit: bool,
) -> RelrPass<T> {
    settle_by(hint, table, size, other_sizes_fit, |words| words.as_ref().len())
}

// The history harnesses use an opaque observation of the encoded words.
// Compute the reservation with the same length projection in both paths.
#[inline]
fn settle_by<T>(
    hint: &mut u64,
    table: Option<ReservedTable<T>>,
    size: EntrySize,
    other_sizes_fit: bool,
    len: impl FnOnce(&T) -> usize,
) -> RelrPass<T> {
    let words = if let Some(ReservedTable { bytes: available, words }) = table {
        let count = len(&words);
        let needed = count as u64 * size.bytes();
        *hint = available.max(needed);
        if needed > available {
            return RelrPass::Retry;
        }
        Some(SettledTable(words))
    } else {
        None
    };
    if other_sizes_fit { RelrPass::Ready(words) } else { RelrPass::Retry }
}

#[cfg(kani)]
/// Use the production pass decision with a count and an opaque observation
/// of the encoded table in place of its backing allocation.
pub fn settle_observed<T>(
    hint: &mut u64,
    available: u64,
    count: usize,
    sample: T,
    size: EntrySize,
    other_fit: bool,
) -> Option<T> {
    let table = ReservedTable { bytes: available, words: (count, sample) };
    match settle_by(hint, Some(table), size, other_fit, |words| words.0) {
        RelrPass::Ready(Some(table)) => Some(table.0.1),
        RelrPass::Retry => None,
        RelrPass::Ready(None) => unreachable!(),
    }
}
