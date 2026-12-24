//! Check copy-job bounds and sources before workers write through shared, unchecked ranges.

use anyhow::{Context, Result};
use bald_address_domains::FileOffset;
use bald_error::{InternalErrorExt as _, implementation::integer_context as int_context};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::OutputSection;
use bald_output_apply_types::{Job, JobGap, JobSpan, OutputRange, prefetch_job_source};
use rayon::prelude::*;

/// Fewer jobs than this are checked faster by one worker.
const PARALLEL_JOBS: usize = 1 << 13;

/// Check ordered, disjoint output bounds and optional source lengths after deletions.
/// Without sources, the writer must check each job before copying it.
pub fn validate_jobs(
    par: &bald_par::Par,
    jobs: &[Job],
    sources: Option<(&[FileRef<'_>], &bald_layout_placement::Deletions)>,
    output_len: usize,
) -> Result<()> {
    // Links with split debug sections have a million jobs or more.
    let misplaced = par.iter(jobs).enumerate().with_min_len(PARALLEL_JOBS).any(|(index, job)| {
        let consumed = index.checked_sub(1).map_or(0, |previous| jobs[previous].output.end());
        job.output.start() < consumed || job.output.end() > output_len
    });
    if misplaced {
        return Err(bald_error::internal("internal error: overlapping output ranges"));
    }
    let Some((files, deletions)) = sources else {
        return Ok(());
    };
    par.iter(jobs).enumerate().try_for_each(|(index, job)| -> Result<()> {
        prefetch_job_source::<false>(files, jobs, index);
        let object = files.get(job.section.file().index()).with_internal_context(|| {
            format!("internal error: copy job references missing input file {}", job.section.file().index())
        })?;
        let section_index = job.section.section().index();
        let source = object.section_bytes(section_index)?;
        let source_size = u64::try_from(source.len()).map_err(|e| int_context(e, "input section is too large"))?;
        let copied_size = source_size
            .checked_sub(deletions.total(job.section))
            .internal_context("internal error: relaxed bytes exceed input section size")?;
        let copied_size =
            usize::try_from(copied_size).map_err(|e| int_context(e, "copy-job size exceeds address space"))?;
        if copied_size != job.output.len() {
            return Err(bald_error::internal(format!(
                "internal error: copy job size {} does not match input section size {copied_size}",
                job.output.len()
            )));
        }
        Ok(())
    })
}

/// The copy job of an input section that keeps `size` bytes at `offset` in its output section.
/// It lies inside that section. That no other section has the same bytes is up to the layout.
#[inline]
pub fn placed_job(
    section: InputSectionId,
    offset: u64,
    size: u64,
    output_section: &OutputSection,
    output: ValidatedOutput,
) -> Result<Job> {
    let end = offset.checked_add(size).internal_context("internal error: fresh copy-job range overflows")?;
    if end > output_section.size {
        return Err(bald_error::internal("internal error: fresh copy job extends outside its output section"));
    }
    let start = output_section
        .offset
        .checked_add(offset)
        .internal_context("internal error: fresh copy-job output range overflows")?;
    let range = output.range(start, size)?;
    let addr =
        output_section.addr.checked_add(offset).internal_context("internal error: fresh copy-job address overflows")?;
    Ok(Job { section, output: range, addr })
}

pub fn validate_spans(
    par: &bald_par::Par,
    jobs: &[Job],
    spans: &[JobSpan],
    outsecs: &[OutputSection],
    output_len: usize,
) -> Result<()> {
    if jobs.is_empty() {
        if spans.is_empty() {
            return Ok(());
        }
        return Err(bald_error::internal("internal error: job spans exist without copy jobs"));
    }
    let mut next_job = 0usize;
    let mut seen = vec![false; outsecs.len()];
    for span in spans {
        let range = span.range();
        if range.is_empty() || range.start != next_job || range.end > jobs.len() {
            return Err(bald_error::internal("internal error: job spans do not partition the copy jobs"));
        }
        let section_index = span.output_section.index();
        let output_section = outsecs
            .get(section_index)
            .with_internal_context(|| format!("internal error: missing output section {section_index}"))?;
        if std::mem::replace(&mut seen[section_index], true) {
            return Err(bald_error::internal("internal error: duplicate copy-job output-section span"));
        }
        let section_start = usize::try_from(output_section.offset)
            .map_err(|e| int_context(e, "output-section offset exceeds address space"))?;
        let section_end = output_section
            .offset
            .checked_add(output_section.size)
            .and_then(|end| usize::try_from(end).ok())
            .context("output-section end exceeds address space")?;
        if section_end > output_len {
            return Err(bald_error::internal("internal error: output section extends past the output image"));
        }
        let outside = |job: &Job| job.output.start() < section_start || job.output.end() > section_end;
        if par.iter(&jobs[range.clone()]).with_min_len(PARALLEL_JOBS).any(outside) {
            return Err(bald_error::internal("internal error: copy job extends outside its output section"));
        }
        next_job = range.end;
    }
    if next_job != jobs.len() {
        return Err(bald_error::internal("internal error: job spans do not cover every copy job"));
    }
    Ok(())
}

pub fn validate_reused_gaps(jobs: &[Job], spans: &[JobSpan], gaps: &[JobGap], outsecs: &[OutputSection]) -> Result<()> {
    if gaps.len() != jobs.len() {
        return Err(bald_error::internal("internal error: reused copy jobs and gap records differ in length"));
    }
    for span in spans {
        let range = span.range();
        let output_section = &outsecs[span.output_section];
        let section_end = output_section
            .offset
            .checked_add(output_section.size)
            .internal_context("internal error: output-section range overflows")?;
        let mut previous_end = output_section.offset;
        for (offset, job) in jobs[range.clone()].iter().enumerate() {
            let gap = gaps[range.start + offset];
            let job_start = u64::try_from(job.output.start())
                .map_err(|error| int_context(error, "copy-job offset exceeds 64-bit output offsets"))?;
            let job_end = u64::try_from(job.output.end())
                .map_err(|error| int_context(error, "copy-job end exceeds 64-bit output offsets"))?;
            let leading = FileOffset::new(job_start)
                .checked_since(previous_end)
                .internal_context("internal error: reused copy-job ranges overlap")?;
            let expected_trailing = if offset + 1 == range.len() {
                section_end
                    .checked_since(FileOffset::new(job_end))
                    .internal_context("internal error: reused copy job exceeds its output section")?
            } else {
                0
            };
            // A gap may stop short where a nested section's own writer fills in.
            if gap.leading() as u64 > leading || gap.trailing() as u64 > expected_trailing {
                return Err(bald_error::internal("internal error: reused copy-job gap metadata is inconsistent"));
            }
            previous_end = FileOffset::new(job_end);
        }
    }
    Ok(())
}

/// Proof that fresh copy jobs and retained-plan merge writes fit the mapped output.
#[derive(Clone, Copy)]
pub struct ValidatedOutput {
    len: usize,
}

impl ValidatedOutput {
    #[inline]
    pub fn new(len: usize, content_end: u64) -> Result<Self> {
        let content_end =
            usize::try_from(content_end).map_err(|e| int_context(e, "output content end exceeds address space"))?;
        if content_end > len {
            return Err(bald_error::internal("internal error: output content extends past the mapped image"));
        }
        Ok(Self { len })
    }

    #[inline]
    pub fn range(self, start: FileOffset, len: u64) -> Result<OutputRange> {
        let start = usize::try_from(start).map_err(|e| int_context(e, "copy-job offset exceeds address space"))?;
        let len = usize::try_from(len).map_err(|e| int_context(e, "copy-job size exceeds address space"))?;
        OutputRange::within(start, len, self.len)
            .internal_context("internal error: copy job extends past the output image")
    }

    #[inline]
    pub fn offset(self, offset: FileOffset) -> usize {
        debug_assert!(offset.get() <= self.len as u64);
        offset.get() as usize
    }
}
