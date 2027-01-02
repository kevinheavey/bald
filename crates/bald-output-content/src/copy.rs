use crate::digest::{EarlyChunks, hash_and_discard_chunks, hash_missing_chunks};
use crate::{CopyError, CopyRequest};
use anyhow::Result;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHT_NOBITS};
use bald_error::InternalErrorExt as _;
use bald_input_cache_state as cache;
use bald_input_cache_types::{SectionCopyRecord, SectionDeletion};
use bald_input_types::{FileRef, InputSectionId, SectionId};
use bald_layout_merge_types::{MergeWrite, MergeWriteGroup, OutputSection};
use bald_output_apply_types::prefetch_job_source;
use bald_output_apply_types::{Job, JobGap, JobSpan, OutputRange};
use bald_output_bytes::copy_bytes;
use bald_output_compare::Context;
use bald_output_content_gate::{ChunkGate, EarlyDigest};
use bald_output_content_validate::{ValidatedOutput, placed_job, validate_jobs, validate_reused_gaps, validate_spans};
use bald_output_digest::DIGEST_CHUNK;
use bald_par::{Par, ParIteratorExt};
use bald_parallel_write::SharedMut;
use rayon::prelude::*;
enum CopyMode<'link> {
    Ordinary,
    Padded(JobGap, Option<(Arch, bool)>),
    Supplied(&'link [u8]),
}
struct JobWriter<'a, 'link> {
    context: Context<'a, 'link>,
    cache: cache::CacheRecorder<'link>,
    error: &'a CopyError,
    output: SharedMut<'a, u8>,
    validated: ValidatedOutput,
}
impl<'link> JobWriter<'_, 'link> {
    /// # Safety
    /// The job length must equal the section's byte length minus its deletions.
    /// Its output and gap ranges must be in bounds and disjoint from other jobs.
    /// A supplied source must be this job's unrelaxed section bytes.
    /// Gaps are cleared, or given `code_fill`'s padding in
    /// executable sections.
    unsafe fn run(&self, par: &Par, job: &Job, mode: CopyMode<'link>) {
        let object = self.context.files[job.section.file().index()];
        let section_index = job.section.section().index();
        // Check the job against its source here, where the copy reads the
        // section anyway, not in a preflight pass over every cold header.
        let bytes = match mode {
            CopyMode::Supplied(source) => Ok(source),
            CopyMode::Ordinary | CopyMode::Padded(..) => object.section_bytes(section_index),
        };
        let source = match bytes.and_then(|source| {
            let copied = (source.len() as u64).checked_sub(self.context.layout.deletions.total(job.section));
            if copied != Some(job.output.len() as u64) {
                return Err(bald_error::internal(format!(
                    "internal error: copy job size {} does not match input section size {copied:?}",
                    job.output.len()
                )));
            }
            Ok(source)
        }) {
            Ok(source) => source,
            Err(error) => {
                self.error.report(job, error);
                return;
            }
        };
        let range = match mode {
            CopyMode::Padded(gap, _) => gap.padded_range(job.output),
            CopyMode::Ordinary | CopyMode::Supplied(_) => job.output.start()..job.output.end(),
        };
        let start = range.start;
        // SAFETY: the worker owns this job and, in padded mode, its
        // validated gaps. The range is in bounds and disjoint from other jobs.
        let bytes = unsafe { self.output.range(range) };
        let destination = if let CopyMode::Padded(gap, code) = mode {
            let fill = |range: &mut [u8], at: usize| match code {
                Some((arch, traps)) => bald_elf_code_fill::code_fill_for(arch, traps, range, at as u64),
                None => range.fill(0),
            };
            let (leading, section, trailing) = gap.split_mut(bytes);
            if !leading.is_empty() {
                fill(leading, start);
            }
            if !trailing.is_empty() {
                fill(trailing, job.output.end());
            }
            section
        } else {
            bytes
        };
        let relaxed = self.context.layout.deletions.relaxed(job.section, source);
        let result = self.context.materialize::<true>(par, job, object, destination, source, &relaxed, |to, from| {
            copy_section_bytes(par, to, from, self.cache);
        });
        if let Err(error) = result {
            self.error.report(job, error);
        }
    }
}
fn copy_section_bytes(par: &Par, destination: &mut [u8], source: &[u8], cache: cache::CacheRecorder<'_>) {
    if bald_output_content_tables::input_hash::copy(cache, source, destination) {
        return;
    }
    bald_output_build::copy_section_bytes(par, destination, source);
}
#[derive(Clone, Copy)]
struct MergeWriter<'a> {
    groups: &'a [MergeWriteGroup<'a>],
    outsecs: &'a [OutputSection],
    output: SharedMut<'a, u8>,
    early_digest: Option<(EarlyDigest<'a>, &'a EarlyChunks)>,
    validated: ValidatedOutput,
    compare_metadata: bool,
}
impl MergeWriter<'_> {
    fn write<const SPLIT: bool>(self, par: &Par) {
        let split_chunk = SPLIT.then_some(4096usize);
        par.iter(self.groups).for_each_par(|par, group| {
            let output_section = &self.outsecs[group.outsec];
            if output_section.flags & SHF_COMPRESSED != 0 {
                return;
            }
            let base = self.validated.offset(output_section.offset);
            let compare = self.compare_metadata && output_section.flags & SHF_ALLOC == 0;
            let write_chunk = |writes: &[MergeWrite<'_>]| {
                for write in writes {
                    let start = base + write.out_off as usize;
                    let source = write.bytes();
                    let len = source.len();
                    // SAFETY: dedup assigned each retained merge write a
                    // distinct in-bounds fragment range.
                    let destination = unsafe { self.output.range(start..start + len) };
                    if !compare || destination != source {
                        copy_bytes(destination, source);
                    }
                }
            };
            if let Some(chunk) = split_chunk.filter(|&size| group.writes().len() > size * 2) {
                par.chunks(group.writes(), chunk).for_each(write_chunk);
            } else {
                write_chunk(group.writes());
            }
            if let Some((digest, chunks)) = self.early_digest.filter(|_| output_section.flags & SHF_EXECINSTR == 0) {
                let (first, last) = group.first_and_last();
                let first_byte = base + first.out_off as usize;
                let end_byte = base + last.out_off as usize + last.bytes().len();
                let first_chunk = first_byte.div_ceil(DIGEST_CHUNK).max(1);
                let end_chunk = (end_byte / DIGEST_CHUNK).min(digest.boundary_chunk);
                hash_and_discard_chunks(
                    self.output,
                    (first_chunk, end_chunk),
                    (chunks, true),
                    digest.early_partials,
                    digest.drop_pages,
                );
            }
        });
    }
}
/// A run of jobs in one output section. The gate counts precisely the
/// bytes this run owns, including any code padding at its boundaries.
struct Piece {
    span: usize,
    jobs: std::ops::Range<usize>,
    bytes: (usize, usize),
    code: Option<(Arch, bool)>,
}

impl Piece {
    #[inline]
    fn gap(&self, index: usize, output: OutputRange, previous: usize) -> JobGap {
        // Each eligible section fits u32, so both gaps fit.
        let mut gap = JobGap::new((output.start() - previous) as u32);
        if index + 1 == self.jobs.end {
            gap.set_trailing((self.bytes.1 - output.end()) as u32);
        }
        gap
    }
}

#[test]
fn padded_jobs_partition_the_exact_bytes_registered_for_each_piece() {
    let code = Some((Arch::X86_64, true));
    let pieces =
        [Piece { span: 0, jobs: 0..2, bytes: (8, 24), code }, Piece { span: 0, jobs: 2..4, bytes: (24, 96), code }];
    let jobs = [(10, 4), (14, 10), (64, 5), (72, 12)];
    let mut ranges = Vec::new();
    for piece in pieces {
        let mut previous = piece.bytes.0;
        for index in piece.jobs.clone() {
            let (start, len) = jobs[index];
            let output = OutputRange::within(start, len, 96).unwrap();
            let gap = piece.gap(index, output, previous);
            ranges.push(gap.padded_range(output));
            previous = output.end();
        }
    }
    assert_eq!(ranges, [8..14, 14..24, 24..69, 69..96]);
}

struct OrderedCopy<'a, 'writer, 'link> {
    jobs: &'a [Job],
    spans: &'a [JobSpan],
    pad: bool,
    writer: &'writer JobWriter<'a, 'link>,
    merge: MergeWriter<'a>,
    gate: Option<&'a ChunkGate<'a>>,
}
impl OrderedCopy<'_, '_, '_> {
    fn run(self, par: &Par, chunk_bytes: usize, overlap_merge: bool) {
        let max_piece_jobs =
            bald_output_policy::output::PRODUCTION.ordered_piece_jobs(bald_pool_topology::linux_hybrid_host());
        let mut pieces = Vec::new();
        let mut span_piece_counts = Vec::with_capacity(self.spans.len());
        for (span_index, span) in self.spans.iter().enumerate() {
            let range = span.range();
            let mut first = range.start;
            let end = range.end;
            let section = &self.merge.outsecs[span.output_section];
            let layout = &self.writer.context.layout;
            let code = (self.pad && section.flags & SHF_EXECINSTR != 0)
                .then(|| (layout.arch, bald_elf_code_fill::traps(layout.lld, &section.name)));
            let mut previous = self.writer.validated.offset(section.offset);
            let mut count = 0usize;
            while first < end {
                let base = self.jobs[first].output.start();
                // Bytes alone let a run of tiny sections (16-64 byte
                // .rodata or .data.rel.ro pieces: 100k+ jobs on ClickHouse)
                // become one piece and the write's tail; each job also costs
                // its relocations and fixed overhead.
                let limit = end.min(first + max_piece_jobs.max(1));
                // Validation proved that the jobs' ends ascend.
                let fits = |job: &Job| job.output.end() - base <= chunk_bytes;
                let next = first + 1 + self.jobs[first + 1..limit].partition_point(fits);
                let mut bytes = (base, self.jobs[next - 1].output.end());
                if code.is_some() {
                    // Assign a gap to the job after it, even across a
                    // piece boundary. Only the last piece owns the tail.
                    bytes.0 = previous;
                    if next == end {
                        bytes.1 = self.writer.validated.offset(section.offset + section.size);
                    }
                    previous = bytes.1;
                }
                pieces.push(Piece { span: span_index, jobs: first..next, bytes, code });
                count += 1;
                first = next;
            }
            span_piece_counts.push(count);
        }
        if let Some(gate) = self.gate {
            gate.register(pieces.iter().map(|piece| piece.bytes));
        }
        let pieces_left: Vec<std::sync::atomic::AtomicUsize> =
            span_piece_counts.into_iter().map(std::sync::atomic::AtomicUsize::new).collect();
        let run = |par: &Par| {
            par.iter(&pieces).for_each_par(|par, piece| {
                let mut at = piece.bytes.0;
                for index in piece.jobs.clone() {
                    prefetch_job_source::<true>(self.writer.context.files, self.jobs, index);
                    let job = &self.jobs[index];
                    let mode = if piece.code.is_some() {
                        let gap = piece.gap(index, job.output, at);
                        at = job.output.end();
                        CopyMode::Padded(gap, piece.code)
                    } else {
                        CopyMode::Ordinary
                    };
                    // SAFETY: preflight checked ordered, disjoint jobs in
                    // their sections. Only simple, non-overlapping sections
                    // use padded pieces, which partition the section above.
                    unsafe { self.writer.run(par, job, mode) };
                }
                if let Some((digest, chunks)) = self.merge.early_digest {
                    self.digest_piece((digest, chunks), piece, &pieces_left);
                }
            });
        };
        if overlap_merge {
            par.join(run, |par| self.merge.write::<true>(par));
        } else {
            run(par);
        }
    }
    fn digest_piece(
        &self,
        (digest, chunks): (EarlyDigest<'_>, &EarlyChunks),
        piece: &Piece,
        pieces_left: &[std::sync::atomic::AtomicUsize],
    ) {
        let span_index = piece.span;
        let output_section = &self.merge.outsecs[self.spans[span_index].output_section.index()];
        // The gate exists with the early digest; it hashes each chunk once
        // the chunk's last writer is done.
        if let Some(gate) = self.gate {
            gate.piece_done(piece.bytes);
        }
        if output_section.flags & SHF_ALLOC != 0
            || pieces_left[span_index].fetch_sub(1, std::sync::atomic::Ordering::AcqRel) != 1
        {
            return;
        }
        let first_chunk = self.writer.validated.offset(output_section.offset).div_ceil(DIGEST_CHUNK).max(1);
        let end_chunk = (self.writer.validated.offset(output_section.offset + output_section.size) / DIGEST_CHUNK)
            .min(digest.boundary_chunk);
        hash_missing_chunks(
            self.merge.output,
            first_chunk,
            end_chunk,
            chunks,
            digest.early_partials,
            digest.drop_pages,
        );
    }
}
#[derive(Clone, Copy)]
pub(super) struct CopyRun {
    overlap_merge: bool,
    validated: ValidatedOutput,
    compare_metadata: bool,
}

impl CopyRun {
    pub(super) const fn overlapped_merge(self) -> bool {
        self.overlap_merge
    }
}

pub(super) fn run<'a>(
    par: &Par,
    request: &CopyRequest<'a, '_>,
    chunks: Option<&'a EarlyChunks>,
    gate: Option<&'a ChunkGate<'a>>,
    copy_error: &CopyError,
    output: SharedMut<'_, u8>,
    pad: bool,
) -> Result<CopyRun> {
    let output_len = output.len();
    let validated = ValidatedOutput::new(output_len, request.inputs.layout.image.file_data_end)?;
    // A fresh write checks each job against its source as it copies it; the
    // reused-output comparison reads sources itself, so it is checked first.
    let check_sources = request.mode.reused || request.mode.compare_reused;
    validate_jobs(
        par,
        request.plan.jobs,
        check_sources.then_some((request.inputs.files, request.inputs.layout.relocation.deletions)),
        output_len,
    )?;
    validate_spans(par, request.plan.jobs, request.plan.spans, request.inputs.layout.relocation.outsecs, output_len)?;
    if request.mode.reused {
        validate_reused_gaps(
            request.plan.jobs,
            request.plan.spans,
            request.plan.job_gaps,
            request.inputs.layout.relocation.outsecs,
        )?;
    }
    let overlap_merge = bald_output_content_tables::merge::overlap_retained(
        request.inputs.layout.merge_writes.groups(),
        request.mode.reused,
        request.mode.prepared_covers_output,
        request.mode.retained_merge_bytes,
        output_len,
    );
    let layout = request.inputs.layout;
    let writer = JobWriter {
        context: Context {
            reuse: request.inputs.reuse,
            files: request.inputs.files,
            resolution: request.inputs.resolution,
            layout: layout.relocation,
        },
        cache: request.inputs.cache,
        error: copy_error,
        output,
        validated,
    };
    // The existing comparison route proves the eight/sixteen-worker classes.
    // Raw merged metadata has no relocations; exact identity avoids stores.
    let compare_metadata = request.mode.reused
        && request.mode.compare_reused
        && request.inputs.reuse.is_none()
        && (output_len >= 1 << 30 || rayon::current_num_threads() == 16)
        && matches!(rayon::current_num_threads(), 8 | 16);
    let merge = MergeWriter {
        groups: request.inputs.layout.merge_writes.groups(),
        outsecs: request.inputs.layout.relocation.outsecs,
        output,
        early_digest: request.early_digest.zip(chunks),
        validated,
        compare_metadata,
    };
    if request.mode.reused && request.mode.compare_reused {
        run_compared(par, &writer, request, output);
    } else if request.mode.reused {
        // Jobs pad their own gaps, so executable sections need no separate
        // code-fill pass over bytes the jobs just wrote.
        let arch = layout.relocation.arch;
        // A job clears the gaps on either side of its bytes: those are its
        // piece of a chunk the gate hashes once every writer is done.
        let piece = |job: &Job, gap: JobGap| {
            let range = gap.padded_range(job.output);
            (range.start, range.end)
        };
        if let Some(gate) = gate {
            gate.register(request.plan.jobs.iter().zip(request.plan.job_gaps).map(|(job, &gap)| piece(job, gap)));
        }
        par.iter(request.plan.spans).for_each_par(|par, span| {
            let section = &layout.relocation.outsecs[span.output_section];
            let code = (section.flags & SHF_EXECINSTR != 0)
                .then(|| (arch, bald_elf_code_fill::traps(layout.relocation.lld, &section.name)));
            let range = span.range();
            let jobs = &request.plan.jobs[range.clone()];
            let lengths = jobs.iter().map(|job| job.output.end() - job.output.start());
            let grain =
                bald_output_policy::output::PRODUCTION.reused_copy_grain(section.flags & SHF_ALLOC != 0, lengths);
            par.iter(jobs).with_max_len(grain).enumerate().for_each_par(|par, (index, job)| {
                prefetch_job_source::<true>(writer.context.files, jobs, index);
                let gap = request.plan.job_gaps[range.start + index];
                // SAFETY: validate_jobs and validate_reused_gaps proved the
                // source lengths and the disjoint output/gap ranges above.
                unsafe { writer.run(par, job, CopyMode::Padded(gap, code)) };
                if let Some(gate) = gate {
                    gate.piece_done(piece(job, gap));
                }
            });
        });
    } else if let Some(chunk_bytes) = request.plan.ordered_chunk_bytes {
        OrderedCopy { pad, jobs: request.plan.jobs, spans: request.plan.spans, writer: &writer, merge, gate }.run(
            par,
            chunk_bytes,
            overlap_merge,
        );
    } else {
        run_fresh(
            par,
            &writer,
            merge,
            overlap_merge,
            request.mode.prepared_covers_output,
            request.inputs.layout.placement_candidates,
        )?;
    }
    Ok(CopyRun { overlap_merge, validated, compare_metadata })
}

pub(super) fn write_retained_merge(
    par: &Par,
    groups: &[MergeWriteGroup<'_>],
    outsecs: &[OutputSection],
    output: SharedMut<'_, u8>,
    early_digest: Option<(EarlyDigest<'_>, &EarlyChunks)>,
    proof: CopyRun,
) {
    MergeWriter {
        groups,
        outsecs,
        output,
        early_digest,
        validated: proof.validated,
        compare_metadata: proof.compare_metadata,
    }
    .write::<false>(par);
}

fn run_fresh<'link>(
    par: &Par,
    writer: &JobWriter<'_, 'link>,
    merge: MergeWriter<'_>,
    overlap_merge: bool,
    prepared_covers_output: bool,
    candidates: &[Option<&[u32]>],
) -> Result<()> {
    let icf_folded = writer.context.layout.icf_folded;
    if writer.context.layout.placements.len() != writer.context.files.len() {
        return Err(bald_error::internal("internal error: input files and placement tables differ in length"));
    }
    let run = |par: &Par| -> Result<()> {
        let cache_ref = writer.cache;
        let record = cache_ref.is_enabled();
        let run_file = |par: &Par, file_index: usize, object: FileRef<'link>| -> Result<()> {
            let context = &writer.context;
            let layout = &context.layout;
            let placements = &layout.placements[file_index];
            if placements.len() != object.sections.len() {
                return Err(bald_error::internal("internal error: input sections and placements differ in length"));
            }
            let fresh = if record {
                None
            } else {
                bald_output_apply::FreshFile::new(object, context.resolution, layout, file_index)
            };
            let mut file_jobs = Vec::new();
            let mut file_dels = Vec::new();
            let listed = candidates.get(file_index).copied().flatten();
            debug_assert!(bald_layout_placement::candidates_cover(placements, listed));
            for section_index in bald_layout_placement::Candidates::new(listed, placements.len()) {
                let section = &object.sections[section_index];
                let placement = &placements.at(section_index);
                let Some(output_id) = placement.out_sec.output_section() else {
                    continue;
                };
                let section_id = InputSectionId::from_usize_unchecked(file_index, section_index);
                if record && section.sh_size == 0 {
                    file_jobs.push(SectionCopyRecord::unwritten(section_index));
                }
                if section.sh_type == SHT_NOBITS
                    || section.sh_size == 0
                    || (!icf_folded.is_empty() && icf_folded.contains(&section_id))
                {
                    continue;
                }
                let output_section = layout
                    .outsecs
                    .get(output_id.index())
                    .internal_context("internal error: fresh copy job references missing output section")?;
                if record && output_section.is_nobits() {
                    file_jobs.push(SectionCopyRecord::unwritten(section_index));
                }
                if output_section.is_nobits()
                    || output_section.ignores_input_contents()
                    || output_section.flags & SHF_COMPRESSED != 0
                {
                    continue;
                }
                let source = object.section_bytes(section_index)?;
                let size = (source.len() as u64)
                    .checked_sub(layout.deletions.total(section_id))
                    .internal_context("internal error: relaxed bytes exceed input section size")?;
                let job = placed_job(section_id, placement.offset, size, output_section, writer.validated)?;
                if let Some(file) = &fresh
                    && section.sh_flags & SHF_ALLOC != 0
                    && source.len() <= 64 << 10
                {
                    // SAFETY: As in JobWriter::run, this range belongs exclusively to this
                    // placed section. No deletions means both lengths agree.
                    let dst = unsafe { writer.output.range(job.output.start()..job.output.end()) };
                    if let Err(error) = context.materialize_fresh(par, file, &job, dst, source) {
                        writer.error.report(&job, error);
                    }
                    continue;
                }
                if record {
                    let section = SectionId::from_usize_unchecked(section_index);
                    file_jobs.push(SectionCopyRecord::new(section, job.output.start() as u64, size));
                    file_dels.extend(
                        layout
                            .deletions
                            .ranges(section_id)
                            .iter()
                            .map(|&(start, len)| SectionDeletion::new(section, start, len)),
                    );
                }
                // SAFETY: size came from the source byte slice minus checked
                // deletion totals, bounds and disjoint finalized placements.
                unsafe { writer.run(par, &job, CopyMode::Supplied(source)) };
            }
            if record && !file_jobs.is_empty() {
                cache::record_jobs(cache_ref, object.cache_record, file_jobs, file_dels);
            }
            if record && !icf_folded.is_empty() {
                bald_output_build::record_folded_comdats(cache_ref, file_index, object, icf_folded);
            }
            Ok(())
        };
        let largest =
            bald_output_policy::output::PRODUCTION.consider_heavy_copy_file(writer.context.files.len()).then(|| {
                writer
                    .context
                    .files
                    .iter()
                    .enumerate()
                    .max_by_key(|(_, object)| object.data.len())
                    .expect("nonempty input set")
            });
        // A run of expensive neighboring files can otherwise end up in one
        // Rayon leaf, leaving no remaining work for another worker to steal.
        // Prepared outputs retain their existing scheduling: copying need
        // not be the task that holds up completion once its faults are hidden.
        let max_files_per_job = if !prepared_covers_output
            && largest
                .is_some_and(|(_, object)| bald_output_policy::output::PRODUCTION.fine_copy_grain(object.data.len()))
            && rayon::current_num_threads() > 1
        {
            1
        } else {
            usize::MAX
        };
        let heavy =
            largest.filter(|(_, object)| bald_output_policy::output::PRODUCTION.heavy_copy_file(object.data.len()));
        if let Some((heavy_index, &heavy_object)) = heavy {
            let (before, from_heavy) = writer.context.files.split_at(heavy_index);
            let after = &from_heavy[1..];
            let (heavy_result, other_result) = par.join(
                |par| run_file(par, heavy_index, heavy_object),
                |par| -> Result<()> {
                    let (before_result, after_result) = par.join(
                        |par| {
                            par.iter(before)
                                .with_max_len(max_files_per_job)
                                .enumerate()
                                .try_for_each_par(|par, (index, &object)| run_file(par, index, object))
                        },
                        |par| {
                            par.iter(after).with_max_len(max_files_per_job).enumerate().try_for_each_par(
                                |par, (index, &object)| run_file(par, heavy_index + 1 + index, object),
                            )
                        },
                    );
                    before_result?;
                    after_result
                },
            );
            heavy_result?;
            other_result?;
        } else {
            par.iter(writer.context.files)
                .with_max_len(max_files_per_job)
                .enumerate()
                .try_for_each_par(|par, (index, &object)| run_file(par, index, object))?;
        }
        Ok(())
    };
    if overlap_merge {
        let (result, ()) = par.join(run, |par| merge.write::<true>(par));
        result
    } else {
        run(par)
    }
}

// Keep optional materialization and its callback out of the ordinary copy loop.
#[inline(never)]
fn run_compared(
    par: &bald_par::Par,
    writer: &JobWriter<'_, '_>,
    request: &CopyRequest<'_, '_>,
    output: SharedMut<'_, u8>,
) {
    // SAFETY: the ordinary run preflight validated these same jobs/spans/gaps
    // and their ownership before selecting either writer. Fallback jobs use
    // the same proof and original writer without an alternate destination.
    unsafe {
        bald_output_compare::run(
            par,
            &writer.context,
            (request.plan.jobs, request.plan.spans, request.plan.job_gaps),
            output,
            writer.error,
            |par, job, (gap, code)| writer.run(par, job, CopyMode::Padded(gap, code)),
        );
    }
}
