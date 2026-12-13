/// Address lookup retaining input-order precedence for overlapping ranges and
/// reverse-input-order precedence for end labels. Normal layouts are disjoint.
pub struct AddressIndex {
    ranges: Vec<(u64, u64, usize)>,
    ends: BTreeMap<u64, usize>,
    overlap: bool,
}
#[inline(always)]
fn containing(ranges: &[(u64, u64, usize)], overlap: bool, value: u64) -> Option<usize> {
    if overlap {
        return ranges
            .iter()
            .filter(|&&(start, end, _)| start <= value && value < end)
            .map(|&(_, _, index)| index)
            .min();
    }
    let pos = ranges.partition_point(|&(start, _, _)| start <= value);
    pos.checked_sub(1).and_then(|pos| {
        let (_, end, index) = ranges[pos];
        (value < end).then_some(index)
    })
}

impl AddressIndex {
    pub fn new(segments: &[Output]) -> Self {
        let mut ranges = Vec::new();
        let mut ends = BTreeMap::new();
        for (index, segment) in segments.iter().enumerate() {
            let start = segment.runtime.address;
            let end = start.checked_add(u64::from(segment.runtime.size)).expect("segment address overflow");
            ends.insert(end, index);
            if end > start {
                ranges.push((start, end, index));
            }
        }
        ranges.sort_unstable();
        let mut max_end = 0;
        let mut overlap = false;
        for &(start, end, _) in &ranges {
            overlap |= start < max_end;
            max_end = max_end.max(end);
        }
        Self { ranges, ends, overlap }
    }
    pub fn containing(&self, value: u64) -> Option<usize> {
        containing(&self.ranges, self.overlap, value)
    }
    pub fn containing_or_end(&self, value: u64) -> Option<usize> {
        self.containing(value).or_else(|| self.ends.get(&value).copied())
    }
}
