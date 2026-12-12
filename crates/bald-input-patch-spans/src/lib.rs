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

// Shared with the bounded gap-destination proof.
include!("gaps.rs");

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

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs;
