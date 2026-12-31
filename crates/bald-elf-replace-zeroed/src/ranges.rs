//! The first of a growing list of address ranges that holds an address.
use std::collections::BTreeMap;

/// Ranges in the order they came. Looking one up scans them only once one overlaps an earlier one.
#[derive(Default)]
pub struct Ranges {
    list: Vec<(u64, u64)>,
    /// Those that can be first for some address, by start. No use once `overlap`.
    by_start: BTreeMap<u64, u64>,
    overlap: bool,
}

fn holds((start, size): (u64, u64), address: u64) -> bool {
    start <= address && address - start < size
}

impl Ranges {
    /// Add a range of `size` bytes from `start`.
    pub fn push(&mut self, start: u64, size: u64) {
        if size == 0 {
            return;
        }
        self.list.push((start, size));
        if self.overlap {
            return;
        }
        let last = start.saturating_add(size - 1);
        match self.by_start.range(..=last).next_back().map(|(&start, &size)| (start, size)) {
            // An earlier range holds all of it: it is first for no address.
            Some(earlier) if holds(earlier, start) && holds(earlier, last) => {}
            Some(earlier) if earlier.0 >= start || holds(earlier, start) => self.overlap = true,
            _ => _ = self.by_start.insert(start, size),
        }
    }

    /// The first range that holds `address`, as its start and size.
    pub fn first(&self, address: u64) -> Option<(u64, u64)> {
        if self.overlap {
            return self.list.iter().copied().find(|&range| holds(range, address));
        }
        let (&start, &size) = self.by_start.range(..=address).next_back()?;
        holds((start, size), address).then_some((start, size))
    }
}

impl FromIterator<(u64, u64)> for Ranges {
    fn from_iter<I: IntoIterator<Item = (u64, u64)>>(ranges: I) -> Self {
        let mut all = Self::default();
        ranges.into_iter().for_each(|(start, size)| all.push(start, size));
        all
    }
}

#[test]
fn the_first_range_is_the_one_a_scan_finds() {
    // Every history of three ranges over a few addresses.
    let all: Vec<(u64, u64)> = (0..5).flat_map(|start| (0..4).map(move |size| (start, size))).collect();
    let mut indexed = 0;
    for case in 0..all.len().pow(3) {
        let history = [0, 1, 2].map(|at| all[case / all.len().pow(at) % all.len()]);
        for count in 0..=3 {
            let ranges: Ranges = history[..count].iter().copied().collect();
            indexed += usize::from(!ranges.overlap);
            for address in 0..9 {
                let scan = history[..count].iter().copied().find(|&range| holds(range, address));
                assert_eq!(ranges.first(address), scan, "{history:?} {address}");
            }
        }
    }
    assert!(indexed > 10_000);
    let top: Ranges = [(u64::MAX - 1, 9), (7, 1)].into_iter().collect();
    assert_eq!((top.first(u64::MAX), top.first(8)), (Some((u64::MAX - 1, 9)), None));
}

#[test]
fn a_hundred_thousand_ranges_are_not_scanned() {
    let mut ranges = Ranges::default();
    for at in 0..100_000 {
        ranges.push(at * 8, 4);
        ranges.push(at * 8, 4);
        assert_eq!(ranges.first(at * 8 + 3), Some((at * 8, 4)));
        assert_eq!(ranges.first(at * 8 + 4), None);
    }
    assert!(!ranges.overlap);
}
