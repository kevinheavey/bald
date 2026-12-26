/// Sorted, merged half-open ranges.
pub struct Ranges(Vec<(u64, u64)>);

impl Ranges {
    pub fn new(ranges: &[(u64, u64)]) -> Self {
        let mut sorted: Vec<(u64, u64)> = ranges.iter().copied().filter(|(from, to)| from < to).collect();
        sorted.sort_unstable();
        Self::from_sorted(sorted)
    }

    #[inline(always)]
    fn from_sorted(mut sorted: Vec<(u64, u64)>) -> Self {
        // Compact the sorted input in place. dedup_by presents the
        // candidate first and the last surviving interval second.
        sorted.dedup_by(|&mut (from, to), last| {
            if from > last.1 {
                return false;
            }
            last.1 = last.1.max(to);
            true
        });
        Self(sorted)
    }

    /// The portions of `[from, to)` not covered by these ranges.
    pub fn gaps(&self, from: u64, to: u64) -> impl Iterator<Item = (u64, u64)> + '_ {
        let index = self.0.partition_point(|&(_, end)| end <= from);
        let mut cursor = from;
        self.0[index..]
            .iter()
            .copied()
            .take_while(move |&(start, _)| start < to)
            .chain(std::iter::once((to, to)))
            .filter_map(move |(start, end)| {
                let gap = (cursor, start.min(to));
                cursor = cursor.max(end).min(to);
                (gap.0 < gap.1).then_some(gap)
            })
    }

    /// Each merged range, in address order.
    pub fn bounds(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.0.iter().copied()
    }

    pub fn contains(&self, address: u64) -> bool {
        let index = self.0.partition_point(|&(from, _)| from <= address);
        index > 0 && address < self.0[index - 1].1
    }

    /// Also include a label immediately after a range's last byte.
    pub fn contains_or_end(&self, address: u64) -> bool {
        let index = self.0.partition_point(|&(from, _)| from <= address);
        index > 0 && address <= self.0[index - 1].1
    }

    /// `contains`, for addresses asked in ascending order: one pass.
    pub fn ascending(&self) -> impl FnMut(u64) -> bool + '_ {
        let mut index = 0;
        move |address| {
            while self.0.get(index).is_some_and(|&(_, end)| end <= address) {
                index += 1;
            }
            self.0.get(index).is_some_and(|&(from, _)| from <= address)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gaps_preserve_boundaries_and_subtract_overlapping_writes() {
        let ranges = Ranges::new(&[(20, 30), (25, 40), (5, 10), (50, 60)]);
        assert_eq!(ranges.gaps(0, 70).collect::<Vec<_>>(), [(0, 5), (10, 20), (40, 50), (60, 70)]);
        assert_eq!(ranges.gaps(7, 55).collect::<Vec<_>>(), [(10, 20), (40, 50)]);
        assert_eq!(ranges.gaps(30, 40).count(), 0);
        assert_eq!(ranges.gaps(40, 50).collect::<Vec<_>>(), [(40, 50)]);
        assert_eq!(ranges.gaps(40, 40).count(), 0);
        assert_eq!(Ranges::new(&[]).gaps(1, 9).collect::<Vec<_>>(), [(1, 9)]);
    }

    #[test]
    fn ascending_queries_match_contains() {
        let ranges = Ranges::new(&[(10, 20), (15, 30), (40, 41), (5, 5), (50, 60)]);
        let mut ascending = ranges.ascending();
        for address in [0, 5, 9, 10, 10, 19, 29, 30, 39, 40, 41, 55, 60, 99] {
            assert_eq!(ascending(address), ranges.contains(address), "{address}");
        }
    }

    #[test]
    fn including_the_end_matches_looking_up_the_preceding_byte_too() {
        let last = u64::MAX;
        for ranges in [Ranges::new(&[]), Ranges::new(&[(0, 1), (10, 20), (5, 5), (15, 23), (23, 24), (last - 2, last)])]
        {
            for at in (0..=25).chain(last - 3..=last) {
                assert_eq!(
                    ranges.contains_or_end(at),
                    ranges.contains(at) || at != 0 && ranges.contains(at - 1),
                    "{at}"
                );
            }
        }
    }

    #[test]
    fn finds_addresses_in_merged_ranges() {
        let ranges = Ranges::new(&[(10, 20), (15, 30), (40, 41), (5, 5)]);
        assert!(!ranges.contains(9) && ranges.contains(10) && ranges.contains(29));
        assert!(!ranges.contains(30) && ranges.contains(40) && !ranges.contains(41));
        assert!(!ranges.contains(5));
    }
}
