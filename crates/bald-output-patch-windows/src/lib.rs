#![forbid(unsafe_code)]
use bald_elf_types::Arch;
use bald_output_patch_validate::{ValidatedPatchOperation, ValidatedWindowPatch, ValidatedWrite};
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

#[inline]
pub fn apply_validated_write(map: &mut [u8], write: &ValidatedWrite) {
    map[write.output().as_range()].copy_from_slice(write.bytes());
}

/// How the output fills the room behind a section that shrank.
pub struct Slack<'a> {
    pub arch: Arch,
    pub lld: bool,
    /// The executable sections' ranges in the output.
    pub exec_ranges: &'a [(usize, usize)],
}

impl Slack<'_> {
    /// No-ops inside an executable section, zeros elsewhere.
    #[inline]
    fn refill(&self, map: &mut [u8], from: usize, to: usize) {
        if to <= from {
            return;
        }
        if self.exec_ranges.iter().any(|&(a, b)| from >= a && to <= b) {
            bald_elf_code_fill::code_fill_for(self.arch, self.lld, &mut map[from..to], from as u64);
        } else {
            map[from..to].fill(0);
        }
    }
}

/// Write what one checked operation changes. Code rewrites come after all others.
#[inline(always)]
pub fn write_operation(map: &mut [u8], operation: &ValidatedPatchOperation<'_>, slack: &Slack<'_>) {
    match operation {
        ValidatedPatchOperation::CodeRewrites(_) => {}
        ValidatedPatchOperation::Window(patch) => {
            copy_window(&mut map[patch.output().as_range()], patch);
            slack.refill(map, patch.output().end(), patch.slot().end());
        }
        ValidatedPatchOperation::Gaps(patch) => {
            for copy in patch.copies() {
                bald_output_bytes::copy_streaming(&mut map[copy.output().as_range()], copy.input());
            }
            slack.refill(map, patch.output().end(), patch.slot().end());
        }
        ValidatedPatchOperation::FieldWrite(write) => apply_validated_write(map, write),
        ValidatedPatchOperation::Resize(patch) => {
            bald_output_bytes::copy_streaming(&mut map[patch.output().as_range()], patch.input());
            slack.refill(map, patch.output().end(), patch.slot().end());
            for write in patch.writes() {
                apply_validated_write(map, write);
            }
        }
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
