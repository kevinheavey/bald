//! Extraction from indexed archives with a unique provider per strong name.
pub mod ordered;
use bald_gc_edges::walk::Stack;

/// Direct owners are loaded eagerly. In positional mode a demand can select
/// a member in the same archive or a later one. A backward reference still
/// resolves when an independent demand selected the earlier member in time.
/// Owner `i` has `demands(i)` strong references, and `provider` names the
/// owner that defines one of them. None indicates an unreadable edge; false
/// indicates a missed provider.
#[expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]
pub fn select<S: Stack<usize>>(
    direct: usize,
    selected: &mut [bool],
    positions: Option<&[usize]>,
    demands: impl Fn(usize) -> usize,
    provider: impl Fn(usize, usize) -> Option<usize>,
) -> Option<bool> {
    let mut pending = S::default();
    for i in 0..direct {
        if !selected[i] {
            selected[i] = true;
            pending.push(i);
        }
    }
    while let Some(i) = pending.pop() {
        for k in 0..demands(i) {
            let j = provider(i, k)?;
            if reaches(positions, i, j) && !selected[j] {
                selected[j] = true;
                pending.push(j);
            }
        }
    }
    if positions.is_some() {
        for i in 0..selected.len() {
            for k in 0..if selected[i] { demands(i) } else { 0 } {
                if !selected[provider(i, k)?] {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

/// Whether the scan still has the archive of `j` ahead of it at `i`.
fn reaches(positions: Option<&[usize]>, i: usize, j: usize) -> bool {
    match positions {
        Some(positions) => positions[i] <= positions[j],
        None => true,
    }
}

/// An index into the compacted population of selected inputs.
#[derive(Clone, Copy)]
pub struct SelectedOwner(std::num::NonZeroUsize);

impl SelectedOwner {
    /// The place of each selected input among them, and nothing for the others.
    pub fn positions(mask: &[bool]) -> Vec<Option<Self>> {
        let mut owners = Vec::with_capacity(mask.len());
        let mut count = 0;
        for &live in mask {
            count += usize::from(live);
            if let Some(rank) = std::num::NonZeroUsize::new(count).filter(|_| live) {
                owners.push(Some(Self(rank)));
            } else {
                owners.push(None);
            }
        }
        owners
    }

    pub fn index(self) -> usize {
        self.0.get() - 1
    }
}
