//! The places of the sections that segments and groups of notes hold, once empty sections have left the order.
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;

/// Take the empty sections out of `order` that `kept` does not keep.
pub fn drop_empty(outsecs: &[OutputSection], order: &mut Vec<OutputSectionId>, kept: impl Fn(OutputSectionId) -> bool) {
    order.retain(|&id| outsecs[id.index()].size != 0 || kept(id));
}

/// Give the segments' first and last section positions in `order`, which is `before` without some sections. A segment
/// that lost all of its sections has none (`first > last`).
pub fn renumber_segments(segments: &mut [Segment], before: &[OutputSectionId], order: &[OutputSectionId]) {
    if before.len() == order.len() {
        return;
    }
    let kept = kept_before(before, order);
    let mut index = 0;
    while index < segments.len() {
        let segment = &mut segments[index];
        if segment.first <= segment.last && segment.last < before.len() {
            let (first, end) = (kept[segment.first], kept[segment.last + 1]);
            (segment.first, segment.last) = if first < end { (first, end - 1) } else { (1, 0) };
        }
        index += 1;
    }
}

/// How many of the first `n` sections of `before` are in `order`, for each `n`.
fn kept_before(before: &[OutputSectionId], order: &[OutputSectionId]) -> Vec<usize> {
    let mut kept = Vec::with_capacity(before.len() + 1);
    let mut count = 0;
    let mut index = 0;
    while index < before.len() {
        kept.push(count);
        if count < order.len() && order[count].index() == before[index].index() {
            count += 1;
        }
        index += 1;
    }
    kept.push(count);
    kept
}

/// The first and last section of each group of notes, and its alignment.
pub fn note_ends(
    groups: &[(usize, usize, u64)],
    order: &[OutputSectionId],
) -> Vec<(OutputSectionId, OutputSectionId, u64)> {
    let mut ends = Vec::with_capacity(groups.len());
    let mut index = 0;
    while index < groups.len() {
        let (first, last, align) = groups[index];
        ends.push((order[first], order[last], align));
        index += 1;
    }
    ends
}

/// The groups that `ends` came from, with positions in `order`, but not those that lost an end.
pub fn renumber_notes(
    ends: &[(OutputSectionId, OutputSectionId, u64)],
    order: &[OutputSectionId],
) -> Vec<(usize, usize, u64)> {
    let mut groups = Vec::with_capacity(ends.len());
    let mut index = 0;
    while index < ends.len() {
        let (first, last, align) = ends[index];
        if let Some(first) = position(first, order)
            && let Some(last) = position(last, order)
        {
            groups.push((first, last, align));
        }
        index += 1;
    }
    groups
}

fn position(section: OutputSectionId, order: &[OutputSectionId]) -> Option<usize> {
    let mut index = 0;
    while index < order.len() {
        if order[index].index() == section.index() {
            return Some(index);
        }
        index += 1;
    }
    None
}
