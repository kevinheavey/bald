//! Bounded reads of the native patch result before code transformations/digests.
//! Planners inspect an instruction window without cloning the output image.
use crate::patched_exec_ranges;
use bald_elf_types::Arch;
use bald_failure::Failure;
use bald_input_cache_patch::PatchPlan;
use bald_output_patch_validate::{
    ValidatedCopy, ValidatedPatchOperation, ValidatedWindowPatch, ValidatedWrite, validate_patch_plan,
};
use bald_range_index::Matches;
use std::ops::Range;

pub struct Preview<'a> {
    length: usize,
    image: &'a [u8],
    operations: Vec<ValidatedPatchOperation<'a>>,
    index: Option<bald_range_index::Index>,
    arch: Arch,
    lld: bool,
    executable: Vec<(usize, usize)>,
}
impl<'a> Preview<'a> {
    pub fn new(image: &'a [u8], plan: &'a PatchPlan) -> anyhow::Result<Self> {
        Self::for_reads(image, plan, 1)
    }
    pub fn for_reads(image: &'a [u8], plan: &'a PatchPlan, reads: usize) -> anyhow::Result<Self> {
        let (arch, executable) = patched_exec_ranges(image)?;
        let validated = validate_patch_plan(image, plan)?;
        Ok(Self::with_ranges(image, plan, reads, arch, executable, validated.into_parts().0))
    }

    fn with_ranges(
        image: &'a [u8],
        plan: &'a PatchPlan,
        reads: usize,
        arch: Arch,
        executable: Vec<(usize, usize)>,
        operations: Vec<ValidatedPatchOperation<'a>>,
    ) -> Self {
        let length = image.len();
        let index = (reads > 8).then(|| {
            bald_range_index::Index::new(operations.iter().enumerate().filter_map(|(id, op)| Some((written(op)?, id))))
        });
        Self { index, length, image, operations, arch, lld: plan.lld, executable }
    }

    /// Read after original-byte repairs, copies, fills and relocation writes,
    /// but before any conditional code rewrite or build-id update.
    pub fn read(&self, range: Range<usize>) -> Option<Vec<u8>> {
        if range.end > self.length {
            return None;
        }
        let mut bytes = vec![0; range.end.checked_sub(range.start)?];
        overlay(&range, &mut bytes, 0..self.image.len(), self.image);
        for id in self.selected(&range) {
            self.replay(&range, &mut bytes, id).ok()?;
        }
        Some(bytes)
    }

    /// What operation `id` does to the bytes that were read from `range`.
    fn replay(&self, range: &Range<usize>, bytes: &mut [u8], id: usize) -> Result<(), Failure> {
        match &self.operations[id] {
            ValidatedPatchOperation::CodeRewrites(_) => {}
            ValidatedPatchOperation::FieldWrite(write) => {
                overlay(range, bytes, write.output().as_range(), write.bytes());
            }
            ValidatedPatchOperation::Window(patch) => {
                gaps(range, bytes, patch, near(patch, range));
                self.fill(range, bytes, patch.output().end()..patch.slot().end())?;
            }
            ValidatedPatchOperation::Gaps(patch) => {
                copies(range, bytes, patch.copies());
                self.fill(range, bytes, patch.output().end()..patch.slot().end())?;
            }
            ValidatedPatchOperation::Resize(patch) => {
                overlay(range, bytes, patch.output().as_range(), patch.input());
                self.fill(range, bytes, patch.output().end()..patch.slot().end())?;
                writes(range, bytes, patch.writes());
            }
        }
        Ok(())
    }

    /// The operations that can change a byte of `range`, in the order they run.
    fn selected(&self, range: &Range<usize>) -> Matches {
        match &self.index {
            Some(index) => Matches::Selected(index.overlapping(range.clone()).into_iter()),
            None => Matches::All(0..self.operations.len()),
        }
    }

    fn fill(&self, range: &Range<usize>, bytes: &mut [u8], whole: Range<usize>) -> Result<(), Failure> {
        let Some(part) = overlap(range, &whole) else {
            return Ok(());
        };
        let destination = bytes.get_mut(part.start - range.start..part.end - range.start).ok_or(Failure::Malformed)?;
        if self.executable.iter().any(|&(a, b)| a <= whole.start && whole.end <= b) {
            padding(self.arch, self.lld, destination, part.start, whole)?;
        } else {
            destination.fill(0);
        }
        Ok(())
    }
}

/// The range that `operation` can write.
fn written(operation: &ValidatedPatchOperation<'_>) -> Option<Range<usize>> {
    match operation {
        ValidatedPatchOperation::FieldWrite(p) => Some(p.output().as_range()),
        ValidatedPatchOperation::Window(p) => Some(p.slot().as_range()),
        ValidatedPatchOperation::Gaps(p) => Some(p.slot().as_range()),
        ValidatedPatchOperation::Resize(p) => Some(p.slot().as_range()),
        ValidatedPatchOperation::CodeRewrites(_) => None,
    }
}

/// The indices of the windows that intersect `range`, or of all windows if
/// there are few. They limit the gap planning of a small read.
fn near(patch: &ValidatedWindowPatch<'_>, range: &Range<usize>) -> Range<usize> {
    let base = patch.output().as_range().start;
    let windows = patch.relative_windows();
    let count = windows.len();
    if count <= 16 || range.end - range.start >= patch.output().len() {
        return 0..count;
    }
    let first = windows.partition_point(|w| base + w.end <= range.start);
    first..windows.partition_point(|w| base + w.start < range.end)
}

/// Copy what lies outside the windows with the given indices, preserving
/// window bytes from prior repairs and operations.
fn gaps(range: &Range<usize>, bytes: &mut [u8], patch: &ValidatedWindowPatch<'_>, near: Range<usize>) {
    let (output, windows, input) = (patch.output().as_range(), patch.relative_windows(), patch.input());
    let mut at = output.start;
    for index in near {
        let window = windows.get(index).unwrap();
        let end = output.start + window.start;
        overlay(range, bytes, at..end, &input[at - output.start..end - output.start]);
        at = output.start + window.end;
    }
    overlay(range, bytes, at..output.end, &input[at - output.start..]);
}

fn copies(range: &Range<usize>, bytes: &mut [u8], copies: &[ValidatedCopy<'_>]) {
    for copy in copies {
        overlay(range, bytes, copy.output().as_range(), copy.input());
    }
}

fn writes(range: &Range<usize>, bytes: &mut [u8], writes: &[ValidatedWrite]) {
    for write in writes {
        overlay(range, bytes, write.output().as_range(), write.bytes());
    }
}

fn overlap(a: &Range<usize>, b: &Range<usize>) -> Option<Range<usize>> {
    let (start, end) = (a.start.max(b.start), a.end.min(b.end));
    (start < end).then_some(start..end)
}
fn overlay(range: &Range<usize>, bytes: &mut [u8], output: Range<usize>, input: &[u8]) {
    if let Some(part) = overlap(range, &output) {
        bytes[part.start - range.start..part.end - range.start]
            .copy_from_slice(&input[part.start - output.start..part.end - output.start]);
    }
}

/// Reproduce the original fill's instruction boundaries, including x86's
/// ten-byte groups and fixed-width targets' partial leading/trailing words.
fn padding(arch: Arch, lld: bool, bytes: &mut [u8], at: usize, whole: Range<usize>) -> Result<(), Failure> {
    let end = at.checked_add(bytes.len()).ok_or(Failure::DoesNotFit)?;
    if at < whole.start || end > whole.end {
        return Err(Failure::Malformed);
    }
    if lld && matches!(arch, Arch::X86_64 | Arch::X86) {
        bytes.fill(0xcc);
        return Ok(());
    }
    if matches!(arch, Arch::X86_64 | Arch::X86) {
        let mut cursor = at;
        while cursor < end {
            let start = whole.start + (cursor - whole.start) / 10 * 10;
            let count = (whole.end - start).min(10);
            let mut nop = [0; 10];
            bald_elf_code_fill::code_fill(arch, &mut nop[..count], start as u64);
            let to = end.min(start + count);
            bytes[cursor - at..to - at].copy_from_slice(&nop[cursor - start..to - start]);
            cursor = to;
        }
    } else {
        let origin = if lld
            && matches!(
                arch,
                Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 | Arch::Ppc32 | Arch::LoongArch64 | Arch::LoongArch32
            ) {
            whole.start
        } else {
            0
        };
        let start = whole.start.max(origin + ((at - origin) & !3));
        let limit = whole.end.min(
            origin
                .checked_add((end - origin).checked_add(3).ok_or(Failure::DoesNotFit)? & !3)
                .ok_or(Failure::DoesNotFit)?,
        );
        let mut fill = vec![0; limit - start];
        bald_elf_code_fill::code_fill_for(arch, lld, &mut fill, start as u64);
        bytes.copy_from_slice(&fill[at - start..end - start]);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
