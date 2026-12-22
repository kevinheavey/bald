#![forbid(unsafe_code)]
use bald_output_patch_validate::{ValidatedPatchOperation, ValidatedWindowPatch};
use rayon::prelude::*;

#[inline]
fn copy_gap(output: &mut [u8], input: &[u8]) {
    if let (Ok(output), Ok(input)) = (<&mut [u8; 8]>::try_from(&mut *output), <&[u8; 8]>::try_from(input)) {
        *output = *input;
    } else {
        bald_output_bytes::copy_streaming(output, input);
    }
}

/// Copy one section's gaps. `output` must cover exactly `patch.output()`.
/// Panics when the output length differs from the validated contribution.
#[inline]
pub fn copy_window(output: &mut [u8], patch: &ValidatedWindowPatch<'_>) {
    assert_eq!(output.len(), patch.output().len());
    let mut at = 0;
    for window in patch.relative_windows().iter() {
        let end = window.start;
        if at < end {
            copy_gap(&mut output[at..end], &patch.input()[at..end]);
        }
        at = window.end;
    }
    if at < output.len() {
        copy_gap(&mut output[at..], &patch.input()[at..]);
    }
}

const MIN_PATCHES: usize = 32;

// Only bytes outside relocation windows contribute to the cutoff.
#[inline]
fn copy_total(copied: usize, size: usize, protected: usize) -> usize {
    copied.saturating_add(size.saturating_sub(protected))
}

#[inline]
fn enough_work(count: usize, copied: usize) -> bool {
    count >= MIN_PATCHES && copied >= 4 << 20
}

// The sorted, non-overlapping ranges are checked before borrowing any
// pieces. The remaining slice starts at the end of the previous range.
#[inline]
fn split_piece(remaining: &mut [u8], previous: usize, start: usize, end: usize) -> (&mut [u8], &mut [u8]) {
    let (_, tail) = remaining.split_at_mut(start - previous);
    tail.split_at_mut(end - start)
}

/// Finish a large window-only program in the current pool, or abstain without
/// writing. Call only after full validation and output transaction staging.
/// Mixed operations and slack fills retain their established execution order.
pub fn parallel_windows(par: &bald_par::Par, output: &mut [u8], operations: &[ValidatedPatchOperation<'_>]) -> bool {
    if operations.len() < MIN_PATCHES || rayon::current_thread_index().is_none() || rayon::current_num_threads() < 2 {
        return false;
    }
    let mut patches = Vec::with_capacity(operations.len());
    let mut copied = 0usize;
    for operation in operations {
        let patch = match operation {
            ValidatedPatchOperation::Window(patch) => patch,
            ValidatedPatchOperation::CodeRewrites(_)
            | ValidatedPatchOperation::Gaps(_)
            | ValidatedPatchOperation::FieldWrite(_)
            | ValidatedPatchOperation::Resize(_) => return false,
        };
        if patch.slot().end() != patch.output().end() || patch.output().end() > output.len() {
            return false;
        }
        let protected = patch.relative_windows().iter().map(|w| w.end - w.start).sum::<usize>();
        copied = copy_total(copied, patch.output().len(), protected);
        if !patch.output().is_empty() {
            patches.push(patch);
        }
    }
    if !enough_work(patches.len(), copied) {
        return false;
    }
    patches.sort_unstable_by_key(|p| p.output().as_range().start);
    if patches.windows(2).any(|p| p[0].output().end() > p[1].output().as_range().start) {
        return false;
    }
    let mut pieces = Vec::with_capacity(patches.len());
    let mut remaining = output;
    let mut previous = 0;
    for patch in patches {
        let range = patch.output().as_range();
        let (piece, tail) = split_piece(remaining, previous, range.start, range.end);
        pieces.push((piece, patch));
        remaining = tail;
        previous = range.end;
    }
    par.into_iter(pieces).for_each(|(out, patch)| copy_window(out, patch));
    true
}
