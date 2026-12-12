/// File ranges owned by nested section and script writers. The gap lookup
/// binary-searches the ends, so both starts and ends must be ordered.
#[derive(Default)]
pub struct NestedRanges(Vec<(u64, u64)>);

/// Coalesce overlapping or adjacent ranges in place.
pub fn coalesce(mut ranges: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    if ranges.len() > 1 {
        ranges.sort_unstable();
        ranges.dedup_by(|next, prior| {
            if next.0 <= prior.1 {
                prior.1 = prior.1.max(next.1);
                true
            } else {
                false
            }
        });
    }
    ranges
}

impl NestedRanges {
    pub fn new(ranges: Vec<(u64, u64)>) -> Option<Self> {
        ranges.iter().all(|&(start, end)| start <= end).then(|| Self(coalesce(ranges)))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn into_ranges(self) -> Vec<(u64, u64)> {
        self.0
    }

    pub fn uncovered(&self, mut start: u64, end: u64, mut emit: impl FnMut((u64, u64))) {
        let first = self.0.partition_point(|&(_, to)| to <= start);
        for &(from, to) in self.0[first..].iter().take_while(|&&(from, _)| from < end) {
            if from > start {
                emit((start, from));
            }
            start = start.max(to);
        }
        if start < end {
            emit((start, end));
        }
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::NestedRanges;

    #[test]
    fn a_shorter_nested_range_cannot_hide_its_enclosing_writer() {
        let nested = NestedRanges::new(vec![(1, 14), (2, 5)]).unwrap();
        let mut pieces = Vec::new();
        nested.uncovered(7, 16, |piece| pieces.push(piece));
        assert_eq!(pieces, [(14, 16)]);
    }
}
