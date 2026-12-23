//! Which sections a segment covers, once empty ones have been dropped.

use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Segment;

/// Number `segments` by `order`, from which `drop_empty_sections` has dropped
/// sections of `before`. One left with no section gets an empty range.
pub fn renumber_segments(segments: &mut [Segment], before: &[OutputSectionId], order: &[OutputSectionId]) {
    if before.len() == order.len() {
        return;
    }
    let mut kept = Vec::with_capacity(before.len() + 1);
    let mut count = 0;
    for section in before {
        kept.push(count);
        count += usize::from(order.get(count) == Some(section));
    }
    kept.push(count);
    for segment in segments.iter_mut().filter(|s| s.first <= s.last && s.last < before.len()) {
        let (first, end) = (kept[segment.first], kept[segment.last + 1]);
        (segment.first, segment.last) = if first < end { (first, end - 1) } else { (1, 0) };
    }
}
