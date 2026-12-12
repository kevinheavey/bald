/// The spans outside merged `windows` of a `len`-byte section, placed past
/// the bytes `deletions` removed before them. `None` unless every deletion
/// lies inside one window, which is what keeps the gaps verbatim.
pub fn gap_copies(windows: &[PatchWindow], deletions: &[(u32, u32)], len: usize) -> Option<Vec<GapCopy>> {
    let mut copies = Vec::with_capacity(windows.len() + 1);
    let (mut at, mut removed, mut next) = (0usize, 0usize, 0usize);
    for window in windows.iter().chain([&PatchWindow { start: len, end: len }]) {
        if window.start > at {
            copies.push(GapCopy { input_start: at, input_end: window.start, output_start: at.checked_sub(removed)? });
        }
        while let Some(&(start, count)) = deletions.get(next) {
            let (start, end) = (start as usize, start as usize + count as usize);
            if start >= window.end && window.end < len {
                break;
            }
            if start < window.start || end > window.end {
                return None;
            }
            removed += count as usize;
            next += 1;
        }
        at = at.max(window.end);
    }
    Some(copies)
}
