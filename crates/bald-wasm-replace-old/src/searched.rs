//! Searches of the data that the replaced inputs leave free.

use bald_wasm_replace_check::indices::{Claimed, ClaimedRange};
use std::collections::BTreeMap;

/// By alignment and length, how many of the free ranges have no room for it.
#[derive(Default)]
pub(crate) struct Searched(BTreeMap<(u64, u64), usize>);

impl Searched {
    /// Claim `len` bytes at the first multiple of `align` in the first of `ranges` (start, size), the same ones in each
    /// call, that has them unclaimed. No claim is given up, so a range without room for as much before has none now.
    pub(crate) fn claim(
        &mut self,
        claimed: &mut Claimed,
        ranges: &[(u64, u64)],
        align: u64,
        len: u64,
    ) -> Option<ClaimedRange> {
        let mut from = self.0.range((align, 0)..=(align, len)).map(|(_, &full)| full).max().unwrap_or(0);
        let mut found = None;
        while let (Some(&(at, size)), None) = (ranges.get(from), found) {
            let base = at.checked_next_multiple_of(align);
            let fits = |&base: &u64| base.checked_add(len).zip(at.checked_add(size)).is_some_and(|(end, to)| end <= to);
            found = base.filter(fits).and_then(|base| claimed.claim(base, len));
            from += 1;
        }
        self.0.insert((align, len), from);
        found
    }
}

#[cfg(test)]
use bald_wasm_replace_check::indices::SegmentPlacement;

#[test]
fn a_range_without_room_is_not_tried_again() {
    let (mut claims, mut searched) = (Claimed::default(), Searched::default());
    let ranges = [(1, 3), (8, 8), (16, 8), (30, 20)];
    let mut claim = |align, len| {
        let claimed = searched.claim(&mut claims, &ranges, align, len);
        claimed.map(|range| SegmentPlacement::Retained(range).base())
    };
    assert_eq!(claim(4, 8), Some(8));
    assert_eq!(claim(4, 8), Some(16));
    // One with less to hold, or another alignment, can go further ahead.
    assert_eq!(claim(1, 3), Some(1));
    assert_eq!(claim(4, 12), Some(32));
    assert_eq!(claim(4, 8), None);
    assert_eq!(claim(4, 4), None);
    assert_eq!(claim(2, 2), Some(30));
}
