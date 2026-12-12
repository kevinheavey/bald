//! Store the common unchanged code layout in one word per input function.
use super::Location;

use bald_ragged_table::RaggedTable;
use bald_wasm_binary::Ref;

pub enum Locations {
    Simple(RaggedTable<u32>),
    Adjusted(RaggedTable<Option<Location>>),
}
pub struct View<'a> {
    pub start: u32,
    removed: &'a [(usize, i64)],
}
impl View<'_> {
    /// Relocation values wrap below zero; byte coordinates remain checked.
    pub fn relocation_address(&self, addend: i64) -> anyhow::Result<u64> {
        if addend < 0 { Ok(u64::from(self.start).wrapping_add_signed(addend)) } else { self.address(addend) }
    }
    pub fn address(&self, addend: i64) -> anyhow::Result<u64> {
        super::address(self.start, self.removed, addend)
    }
}
impl Locations {
    pub fn shift(&mut self, keys: &[Ref], delta: u32) -> anyhow::Result<()> {
        self.try_shift(keys, delta).ok_or_else(|| anyhow::anyhow!("code section overflow"))
    }
    #[inline(always)]
    fn try_shift(&mut self, keys: &[Ref], delta: u32) -> Option<()> {
        if delta == 0 {
            return Some(());
        }
        for &(oi, ci) in keys {
            let start = self.start_mut((oi, ci))?;
            *start = start.checked_add(delta)?;
        }
        Some(())
    }
    #[inline]
    fn start_mut(&mut self, (oi, ci): Ref) -> Option<&mut u32> {
        match self {
            Self::Simple(starts) => starts.get_mut(oi)?.get_mut(ci).filter(|start| **start != 0),
            Self::Adjusted(entries) => Some(&mut entries.get_mut(oi)?.get_mut(ci)?.as_mut()?.start),
        }
    }
    pub fn new(lengths: impl IntoIterator<Item = usize>) -> Self {
        Self::Simple(RaggedTable::filled(lengths, 0))
    }
    /// Lend the dense starts for an object known not to rewrite segment IDs.
    /// A prior adjusted body keeps the general representation authoritative.
    pub fn unchanged_row(&mut self, object: usize) -> Option<&mut [u32]> {
        match self {
            Self::Simple(starts) => starts.get_mut(object),
            Self::Adjusted(_) => None,
        }
    }
    pub fn insert(&mut self, r: Ref, location: Location) {
        // Native function starts follow both a count and a body-size prefix,
        // so zero is normally free. Retain the complete domain, including
        // zero, and all compression/index-growth adjustments by promoting.
        if (location.start == 0 || !location.removed.is_empty())
            && let Self::Simple(starts) = self
        {
            let starts = std::mem::replace(starts, RaggedTable::filled([], 0));
            *self =
                Self::Adjusted(starts.map(|start| (start != 0).then(|| Location { start, removed: Box::default() })));
        }
        match self {
            Self::Simple(starts) => starts[r.0][r.1] = location.start,
            Self::Adjusted(entries) => entries[r.0][r.1] = Some(location),
        }
    }
    #[inline]
    pub fn get(&self, r: Ref) -> Option<View<'_>> {
        match self {
            Self::Simple(starts) => {
                let start = *starts.get(r.0)?.get(r.1)?;
                (start != 0).then_some(View { start, removed: &[] })
            }
            Self::Adjusted(entries) => {
                let location = entries.get(r.0)?.get(r.1)?.as_ref()?;
                Some(View { start: location.start, removed: &location.removed })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    #[test]
    fn shifts_reject_holes_in_both_representations() {
        let mut locations = Locations::new([2]);
        assert!(locations.shift(&[(0, 1)], 0).is_ok());
        assert!(locations.shift(&[(0, 1)], 1).is_err());
        assert!(locations.get((0, 1)).is_none());
        locations.insert((0, 0), Location::default());
        assert!(locations.shift(&[(0, 1)], 1).is_err());
        locations.shift(&[(0, 0)], 2).unwrap();
        assert_eq!(locations.get((0, 0)).unwrap().start, 2);
    }
    #[test]
    fn unchanged_rows_preserve_holes_and_promote_with_adjustments() {
        let mut locations = Locations::new([0, 3, 1]);
        assert!(locations.unchanged_row(0).unwrap().is_empty());
        locations.unchanged_row(1).unwrap()[2] = 19;
        assert!(locations.get((1, 0)).is_none());
        assert_eq!(locations.get((1, 2)).unwrap().start, 19);
        locations.insert((2, 0), Location { start: 23, removed: vec![(3, -1)].into() });
        assert!(locations.unchanged_row(1).is_none());
        assert_eq!(locations.get((1, 2)).unwrap().address(4).unwrap(), 23);
        assert_eq!(locations.get((2, 0)).unwrap().address(4).unwrap(), 28);
    }

    #[test]
    fn compact_locations_keep_holes_full_starts_and_adjusted_replacements() {
        for zero_first in [false, true] {
            let mut actual = Locations::new([0, 7, 1]);
            let mut expected = BTreeMap::new();
            let inputs = [
                ((1, 3), if zero_first { 0 } else { 11 }, vec![]),
                ((2, 0), u32::MAX, vec![]),
                ((1, 1), 37, vec![]),
                ((1, 6), 89, vec![(5, -2), (10, 1)]),
                ((1, 3), 0, vec![]),
                ((1, 1), u32::MAX, vec![(3, 2), (12, 4)]),
                ((1, 6), 1, vec![]),
            ];
            for (key, start, removed) in inputs {
                actual.insert(key, Location { start, removed: removed.clone().into_boxed_slice() });
                expected.insert(key, (start, removed));
                for row in 0..4 {
                    for column in 0..9 {
                        let key = (row, column);
                        let actual = actual.get(key);
                        let expected = expected.get(&key);
                        assert_eq!(actual.is_some(), expected.is_some());
                        if let (Some(actual), Some((start, removed))) = (actual, expected) {
                            assert_eq!(actual.start, *start);
                            assert_eq!(actual.removed, removed);
                            let old = Location { start: *start, removed: removed.clone().into_boxed_slice() };
                            for addend in [i64::MIN, -1, 0, 2, 3, 4, 5, 9, 10, 12, i64::MAX] {
                                assert_eq!(
                                    actual.address(addend).map_err(|e| e.to_string()),
                                    old.address(addend).map_err(|e| e.to_string())
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    #[kani::unwind(3)]
    fn zero_start() {
        check(false);
    }
    #[kani::proof]
    #[kani::unwind(3)]
    fn growing_body() {
        check(true);
    }
    fn check(growth: bool) {
        use super::{Location, Locations};
        let mut table = Locations::new([2]);
        let a = u32::from(kani::any::<u16>()) + 1;
        let delta = u32::from(kani::any::<u16>());
        let present: bool = kani::any();
        if present {
            table.insert((0, 0), Location { start: a, ..Location::default() });
        }
        let entry = if growth { Location { start: 1, removed: Box::new([(1, -2)]) } } else { Location::default() };
        table.insert((0, 1), entry);
        assert!(table.unchanged_row(0).is_none());
        assert_eq!(table.get((0, 0)).map(|v| v.start), present.then_some(a));
        table.insert((0, 0), Location { start: 2, ..Location::default() });
        assert!(table.try_shift(&[(0, 1)], delta).is_some());
        assert_eq!(table.get((0, 0)).unwrap().start, 2);
        let view = table.get((0, 1)).unwrap();
        assert_eq!(
            super::super::coordinate(view.start, view.removed, 1).ok(),
            Some(u64::from(delta) + if growth { 4 } else { 1 })
        );
        kani::cover!(delta == 0, "no shift");
    }
}
