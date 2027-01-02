pub mod scratch;
use anyhow::Result;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::FileRef;
use bald_output_apply_types::{Job, JobGap, JobSpan, RelocationLayout, prefetch_job_source};
use bald_par::ParIteratorExt;
use bald_parallel_write::SharedMut;
use bald_resolve_types::Resolution;
use rayon::prelude::*;

/// The jobs that failed, and why.
#[derive(Default)]
pub struct JobErrors(bald_par::Mutex<Vec<(Job, anyhow::Error)>>);

impl JobErrors {
    #[cold]
    pub fn report(&self, job: &Job, error: anyhow::Error) {
        self.0.with(|errors| errors.push((*job, error)));
    }
    /// In the order of the inputs, whichever worker ended first.
    pub fn into_inner(self) -> Vec<(Job, anyhow::Error)> {
        let mut errors = self.0.into_inner();
        errors.sort_by_key(|(job, _)| (job.section.file().index(), job.section.section().index()));
        errors
    }
}

pub struct Context<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub layout: RelocationLayout<'a, 'link>,
    pub reuse: Option<&'a bald_elf_reuse::Reuse>,
}

impl<'link> Context<'_, 'link> {
    /// Materialize one contribution, retaining the caller's specialized copy.
    /// `INSPECT` preserves the direct writer's diagnostic-field restoration.
    #[inline(always)]
    #[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
    pub fn materialize<const INSPECT: bool>(
        &self,
        par: &bald_par::Par,
        job: &Job,
        object: FileRef<'link>,
        destination: &mut [u8],
        source: &'link [u8],
        relaxed: &[u8],
        copy: impl FnOnce(&mut [u8], &[u8]),
    ) -> Result<()> {
        copy(destination, relaxed);
        bald_output_apply::apply_relocations(par, job, destination, object, self.resolution, &self.layout, source)?;
        if INSPECT && self.layout.report_errors.is_some() && self.layout.lld {
            bald_output_apply_inspection::restore_fields(
                destination,
                source,
                job,
                object,
                self.resolution,
                &self.layout,
            )?;
        }
        self.finish(job, object, destination)
    }

    /// The caller has already checked that this fresh section needs neither a split
    /// copy nor an input hash. Legacy arrays still reverse after relocation.
    #[inline(always)]
    pub fn materialize_fresh(
        &self,
        par: &bald_par::Par,
        file: &bald_output_apply::FreshFile<'_, 'link>,
        job: &Job,
        destination: &mut [u8],
        source: &'link [u8],
    ) -> Result<()> {
        destination.copy_from_slice(source);
        file.apply(par, job, destination, source)?;
        self.finish(job, self.files[job.section.file().index()], destination)
    }

    #[inline]
    fn finish(&self, job: &Job, object: FileRef<'link>, destination: &mut [u8]) -> Result<()> {
        let index = job.section.section().index();
        let placement = self.layout.placements[job.section.file().index()].at(index);
        let output = &self.layout.outsecs[placement.out_sec.output_index()];
        if let Some(array) = bald_layout_placement_rules::legacy::Array::for_section(
            object,
            job.section.section(),
            output,
            self.layout.lld,
        )? {
            array.reverse(destination);
        }
        Ok(())
    }

    fn render(&self, par: &bald_par::Par, job: &Job, destination: &mut [u8], limit: usize) -> Result<bool> {
        let object = self.files[job.section.file().index()];
        let index = job.section.section().index();
        let large = destination.len() > limit;
        if large && object.relocation_count(index) != 0 {
            // Leave lazy CREL decoding to the canonical scratch reader. Do not
            // retain a large debug relocation table to decide it is nonempty.
            return Ok(false);
        }
        let source = object.section_bytes(index)?;
        let relaxed = self.layout.deletions.relaxed(job.section, source);
        if destination.len() != relaxed.len() {
            anyhow::bail!("copy-job length differs from relaxed section");
        }
        // Relocation-free contributions need no scratch rendering. Validate
        // even a zero-count lazy table, then compare exact relaxed bytes.
        // Plain copies need no retained transformation, even with a session.
        if object.relocation_count(index) == 0
            && object.relas_scratch(index)?.is_empty()
            && bald_layout_placement_rules::legacy::Array::for_section(
                object,
                job.section.section(),
                &self.layout.outsecs[self.layout.placements[job.section.file().index()].target(index).output_index()],
                self.layout.lld,
            )?
            .is_none()
            && destination == relaxed.as_ref()
        {
            return Ok(true);
        }
        if large {
            return Ok(false);
        }
        scratch::update_bounded(destination, limit, |buffer| {
            self.materialize::<false>(par, job, object, buffer, source, &relaxed, bald_output_bytes::copy_bytes)
        })
    }
}

fn fill(bytes: &mut [u8], code: Option<(Arch, bool)>, at: usize) -> Result<()> {
    let materialize = |bytes: &mut [u8]| match code {
        Some((arch, traps)) => bald_elf_code_fill::code_fill_for(arch, traps, bytes, at as u64),
        None => bytes.fill(0),
    };
    if !scratch::update(bytes, |buffer| {
        materialize(buffer);
        Ok(())
    })? {
        materialize(bytes);
    }
    Ok(())
}

/// # Safety
/// Jobs/spans/gaps must have passed the ordinary copy preflight: every job's
/// output length equals its relaxed input, and output/gap ranges are in bounds
/// and disjoint. The fallback receives only those same validated jobs/gaps,
/// and the `Par` of the worker that runs it.
pub unsafe fn run<F>(
    par: &bald_par::Par,
    context: &Context<'_, '_>,
    plan: (&[Job], &[JobSpan], &[JobGap]),
    output: SharedMut<'_, u8>,
    error: &JobErrors,
    fallback: F,
) where
    F: Fn(&bald_par::Par, &Job, (JobGap, Option<(Arch, bool)>)) + Sync,
{
    let (all_jobs, spans, gaps) = plan;
    // The sixteen-worker comparison class also covers sub-GiB content.
    // Keep the compact route's existing 1GiB gate. Scratch stays bounded
    // at 16MiB across all workers, allocated only as jobs need it.
    let workers = rayon::current_num_threads();
    let metadata_limit = if context.reuse.is_none()
        && (workers == 16 || output.len() >= 1 << 30)
        && matches!(workers, 8 | 16)
        && bald_output_compare_policy::enabled(output.len(), true)
    {
        scratch::METADATA_LIMIT
    } else {
        scratch::LIMIT
    };

    par.iter(spans).for_each_par(|par, span| {
        let section = &context.layout.outsecs[span.output_section];
        let traps = bald_elf_code_fill::traps(context.layout.lld, &section.name);
        let code = (section.flags & SHF_EXECINSTR != 0).then_some((context.layout.arch, traps));
        let limit = if section.flags & SHF_ALLOC == 0 { metadata_limit } else { scratch::LIMIT };

        let range = span.range();
        let jobs = &all_jobs[range.clone()];
        let loaded = section.flags & SHF_ALLOC != 0;
        let grain = bald_output_policy::output::PRODUCTION
            .reused_copy_grain(loaded, jobs.iter().map(|job| job.output.end() - job.output.start()));
        par.iter(jobs).with_max_len(grain).enumerate().for_each_par(|par, (index, job)| {
            prefetch_job_source::<true>(context.files, jobs, index);
            let gap = gaps[range.start + index];
            let start = job.output.start();
            let end = job.output.end();
            let result = (|| -> Result<bool> {
                // SAFETY: caller proved disjoint in-bounds ownership and lengths.
                if !context.render(par, job, unsafe { output.range(start..end) }, limit)? {
                    return Ok(false);
                }
                // SAFETY: each validated gap belongs exclusively to this job.
                unsafe {
                    if gap.leading() > 0 {
                        fill(output.range(start - gap.leading()..start), code, start - gap.leading())?;
                    }
                    if gap.trailing() > 0 {
                        fill(output.range(end..end + gap.trailing()), code, end)?;
                    }
                }
                Ok(true)
            })();
            match result {
                Ok(true) => {}
                Ok(false) => fallback(par, job, (gap, code)),
                Err(value) => error.report(job, value),
            }
        });
    });
}

#[cfg(test)]
mod tests;
