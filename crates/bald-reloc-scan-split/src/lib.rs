//! Splitting a large object's relocation scan into parallel parts.

use bald_input_types::ObjectFile;
use bald_layout_placement::{DROPPED, MERGE_SEC, Placement};

/// Section ranges of about 2 MiB of placed section bytes, for an object
/// with at least 8 MiB of them; otherwise none, and the object scans whole.
pub fn split_sections(object: &ObjectFile, placements: &[Placement]) -> Vec<std::ops::Range<usize>> {
    const SPLIT: u64 = 8 << 20;
    const PART: u64 = 2 << 20;
    // Relocated section bytes live in the file: a smaller file cannot reach
    // the split, so skip pricing its sections (most of a link's objects).
    if (object.data.len() as u64) < SPLIT || rayon::current_num_threads() == 1 {
        return Vec::new();
    }
    let weight = |index: usize, placement: &Placement| {
        if placement.out_sec == DROPPED || placement.out_sec == MERGE_SEC {
            0
        } else {
            object.sections.get(index).map_or(0, |shdr| shdr.sh_size)
        }
    };
    // Saturating: a malformed object's section sizes may sum past u64.
    let total = placements
        .iter()
        .enumerate()
        .fold(0u64, |total, (index, placement)| total.saturating_add(weight(index, placement)));
    if total < SPLIT {
        return Vec::new();
    }
    let mut ranges = Vec::new();
    let (mut start, mut bytes) = (0, 0);
    for (index, placement) in placements.iter().enumerate() {
        bytes = weight(index, placement).saturating_add(bytes);
        if bytes >= PART {
            ranges.push(start..index + 1);
            (start, bytes) = (index + 1, 0);
        }
    }
    if start < placements.len() {
        ranges.push(start..placements.len());
    }
    ranges
}
