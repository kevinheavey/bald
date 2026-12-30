//! Tentative storage: what all files together ask of it.
use bald_macho_link_synthetics::common::Definition;

/// The power of two that tentative storage is aligned to. As ld64 does,
/// storage without a stated one is aligned to its size, up to `cap`.
#[inline]
pub fn alignment(size: u64, stated: u8, cap: u8) -> u8 {
    if stated != 0 {
        return stated;
    }
    // The least power of two that is not below the size.
    let own = (64 - size.saturating_sub(1).leading_zeros()) as u8;
    if own < cap { own } else { cap }
}

/// Add a later file's definition of a name. The larger one says whether the
/// name is hidden, and the later one if they have one size.
#[inline]
pub fn add(all: &mut Definition, new: Definition) {
    if new.size >= all.size {
        all.size = new.size;
        all.private = new.private;
        all.object = new.object;
    }
    if new.align > all.align {
        all.align = new.align;
    }
}

#[test]
fn storage_is_aligned_to_its_size() {
    for size in (0..70).chain([(1 << 40) - 1, 1 << 40, (1 << 40) + 1, 1 << 63, (1 << 63) + 1, u64::MAX]) {
        let own = size.checked_next_power_of_two().map_or(64, |size| size.trailing_zeros() as u8);
        assert_eq!((alignment(size, 0, 15), alignment(size, 0, 64)), (own.min(15), own));
        assert_eq!(alignment(size, 3, 2), 3);
    }
}
