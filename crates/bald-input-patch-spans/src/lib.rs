pub mod relocations;
pub mod union;
#[repr(C)]
#[derive(Clone, Copy)]
pub struct PatchWindow {
    pub start: usize,
    pub end: usize,
}

impl PatchWindow {
    #[inline]
    fn from_pair((start, end): (usize, usize)) -> Self {
        Self { start, end }
    }
}

const _: [(); std::mem::size_of::<(usize, usize)>()] = [(); std::mem::size_of::<PatchWindow>()];

/// New input bytes `input_start..input_end` (section-relative) belong at
/// `output_start` in the section's relaxed output.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct GapCopy {
    pub input_start: usize,
    pub input_end: usize,
    pub output_start: usize,
}

/// The spans outside merged `windows` of a `len`-byte section, placed past
/// the bytes `deletions` removed before them. `None` unless every deletion
/// lies inside one window, which is what keeps the gaps verbatim.
pub fn gap_copies(windows: &[PatchWindow], deletions: &[(u32, u32)], len: usize) -> Option<Vec<GapCopy>> {
    let mut copies = Vec::with_capacity(windows.len() + 1);
    let (mut at, mut removed, mut next) = (0usize, 0usize, 0usize);
    for window in windows.iter().chain([&PatchWindow { start: len, end: len }]) {
        if window.start < at || window.start > window.end || window.end > len {
            return None;
        }
        if window.start > at {
            copies.push(GapCopy { input_start: at, input_end: window.start, output_start: at.checked_sub(removed)? });
        }
        let mut previous_end = window.start;
        while let Some(&(start, count)) = deletions.get(next) {
            let start = start as usize;
            if start >= window.end && window.end < len {
                break;
            }
            let end = start.checked_add(count as usize)?;
            if start < previous_end || end > window.end || count == 0 {
                return None;
            }
            previous_end = end;
            removed += count as usize;
            next += 1;
        }
        at = window.end;
    }
    Some(copies)
}

/// Convert an already merged union without walking it again to merge it.
/// Fingerprinting proves the sorted, disjoint interval boundaries; retaining
/// those boundaries also retains exactly the bytes covered by its window hash.
#[inline]
pub(crate) fn windows_from_union(sorted: Vec<(usize, usize)>) -> Vec<PatchWindow> {
    // Equal-sized records let Vec's in-place collector reuse the input buffer.
    sorted.into_iter().map(PatchWindow::from_pair).collect()
}

/// Merge sorted restore windows. Relocations closer than a window apart
/// share one: every window restores the old output's bytes, so restoring
/// their union is the same patch.
pub fn merged_windows(sorted: Vec<(usize, usize)>) -> Vec<PatchWindow> {
    let mut windows = windows_from_union(sorted);
    windows.dedup_by(|current, previous| {
        if current.start <= previous.end {
            previous.end = previous.end.max(current.end);
            true
        } else {
            false
        }
    });
    windows
}

/// A resize that still needs authenticated ownership of non-padding tail bytes.
pub struct ProtectedTail {
    pub section: bald_input_types::SectionId,
    pub offset: u64,
    pub size: u64,
    pub capacity: u64,
}

/// The size in the relaxed output of a symbol that starts at `start` in its input, as `Deletions::remap_size` has it.
pub fn relaxed_size(deletions: &[(u32, u32)], start: u64, size: u64) -> u64 {
    let Some(end) = start.checked_add(size).filter(|_| !deletions.is_empty()) else {
        return size;
    };
    // Skip unrelated predecessors without scanning them per symbol.
    let first = deletions.partition_point(|&(offset, count)| u64::from(offset) + u64::from(count) <= start);
    let removed = deletions[first..]
        .iter()
        .take_while(|&&(offset, count)| u64::from(offset) + u64::from(count) <= end)
        .map(|&(_, count)| u64::from(count))
        .sum::<u64>();
    size.saturating_sub(removed)
}

#[cfg(test)]
mod tests;
