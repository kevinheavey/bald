pub mod symbol_metadata;
use anyhow::{Context, Result, bail};
use bald_address_domains::FileOffset;
use bald_elf_types::{SHF_COMPRESSED, SHT_NOBITS};
use bald_error::InternalErrorExt as _;
use bald_error::implementation::integer_context as int_context;
use bald_input_cache_state as cache;
use bald_input_cache_types::{SectionCopyRecord, SectionDeletion};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId, ObjectFile, SectionId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Placement;
use bald_layout_placement::{Deletions, Placements};
use bald_output_apply_types::{Job, JobSpan, OutputRange};
use bald_par::Par;
use bald_parallel_write::UninitVec;
use rayon::prelude::*;
use std::num::{NonZeroU32, NonZeroU64};
use std::sync::atomic::{AtomicBool, Ordering};

/// Copy one complete section, sharing large transfers between workers.
/// A partial link can leave hundreds of MiB in a single relocation table.
#[inline]
pub fn copy_section_bytes(par: &Par, destination: &mut [u8], source: &[u8]) {
    copy_section(par, destination, source, None);
}

/// Copy a relocation table directly to a partial link's output mapping.
pub fn copy_partial_table(par: &Par, destination: &mut [u8], source: &[u8]) {
    let limit = bald_output_policy::output::PRODUCTION.partial_writers(rayon::current_num_threads());
    copy_section(par, destination, source, limit);
}

#[inline]
fn copy_section(par: &Par, destination: &mut [u8], source: &[u8], limit: Option<usize>) {
    assert_eq!(destination.len(), source.len());
    let Some(chunk) =
        bald_output_policy::output::PRODUCTION.large_section_copy_chunk(source.len(), rayon::current_num_threads)
    else {
        destination.copy_from_slice(source);
        return;
    };
    let chunk = limit.map_or(chunk, |n| chunk.max(source.len().div_ceil(n)));
    par.chunks(source, chunk)
        .zip(par.chunks_mut(destination, chunk))
        .for_each(|(source, destination)| destination.copy_from_slice(source));
}

/// Compressed contents and the output section that owns them.
pub struct DebugBlob {
    pub section: OutputSectionId,
    /// ELF compression header followed by the codec's ordered stream.
    pub parts: Vec<Vec<u8>>,
}
impl DebugBlob {
    pub fn size(&self) -> u64 {
        self.parts.iter().map(|bytes| bytes.len() as u64).sum()
    }
}
const _: [(); std::mem::size_of::<(OutputSectionId, Vec<u8>)>()] = [(); std::mem::size_of::<DebugBlob>()];
#[derive(Clone, Copy)]
pub struct JobLayout<'a, 'link> {
    pub outsecs: &'a [OutputSection],
    pub placements: &'a [Placements],
    /// See `bald_layout_types::SectionLayout::placement_candidates`.
    pub candidates: &'a [Option<&'link [u32]>],
    pub icf_folded: &'a bald_folded_sections::FoldedSections,
    pub deletions: &'a Deletions,
    /// `SectionLayout::linker_contents`: bytes the linker's own writers
    /// fill in sections that hold inputs too.
    pub linker_contents: &'a [(OutputSectionId, u64, u64)],
    /// Script data that restarts no-op padding. LLD fills whole input gaps
    /// with traps before the late auxiliary writer overlays script bytes.
    pub script_writes: &'a [bald_layout_script_types::ScriptWrite],
    pub lld: bool,
    /// Build only these output sections' jobs (all when `None`).
    pub only: Option<&'a [bool]>,
}
impl<'a, 'link> JobLayout<'a, 'link> {
    pub fn of(layout: &'a bald_layout_types::Layout<'link>) -> Self {
        Self {
            outsecs: &layout.sections.outsecs,
            placements: &layout.sections.placements,
            candidates: &layout.sections.placement_candidates,
            icf_folded: &layout.sections.icf_folded,
            deletions: &layout.relocations.deletions,
            linker_contents: &layout.sections.linker_contents,
            script_writes: &layout.script.script_writes,
            lld: layout.target.lld,
            only: None,
        }
    }
}

/// A queued copy always writes bytes. The largest inline value means
/// recompute from the same section and deletion table during scatter.
#[derive(Clone, Copy)]
#[repr(transparent)]
struct CopyLength(NonZeroU32);

impl CopyLength {
    fn new(size: NonZeroU64) -> Self {
        Self(NonZeroU32::try_from(size).unwrap_or(NonZeroU32::MAX))
    }

    fn resolve(self, recompute: impl FnOnce() -> u64) -> NonZeroU64 {
        if self.0 == NonZeroU32::MAX {
            NonZeroU64::new(recompute()).expect("a staged copy cannot lose its bytes during scatter")
        } else {
            self.0.into()
        }
    }
}

/// Build the copy jobs, grouped by output section, ascending in file order
/// within each group — the flat list the write phase consumes, plus one
/// [`JobSpan`] per non-empty group in ascending output-offset order.
pub fn build_jobs<'link, const RECORD: bool>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: cache::CacheRecorder<'_>,
    files: &[FileRef<'link>],
    layout: JobLayout<'_, 'link>,
    in_place_cursors: bool,
) -> Result<(Vec<Job>, Vec<JobSpan>)> {
    build_jobs_with_coverage::<RECORD>(par, storage, cache_session, files, layout, in_place_cursors)
        .map(|(jobs, spans, _)| (jobs, spans))
}

/// As [`build_jobs`], also reporting whether the table accounts for
/// nonempty inputs in ordinary file-backed code sections. The gap writer
/// checks the output section types and excludes relaxation separately.
pub fn build_jobs_with_coverage<'link, const RECORD: bool>(
    par: &Par,
    storage: &'link LinkStorage,
    cache_session: cache::CacheRecorder<'_>,
    files: &[FileRef<'link>],
    layout: JobLayout<'_, 'link>,
    in_place_cursors: bool,
) -> Result<(Vec<Job>, Vec<JobSpan>, bool)> {
    let nsec = layout.outsecs.len();
    let starts_len = check_job_tables(files, layout)?;
    let record = RECORD && cache_session.is_enabled();
    // With split DWARF/orphan sections the file-by-output matrix can require
    // hundreds of gigabytes while almost every entry is zero.
    if nsec > 256 && starts_len > 1 << 20 {
        let validated = validate_job_inputs(par, files, layout)?;
        let (jobs, spans) = build_sparse_jobs(par, cache_session, files, layout, validated, record);
        return Ok((jobs, spans, false));
    }
    let missing_code = AtomicBool::new(layout.only.is_some());
    // Stage 1: per-file job lists (section order) + per-output-section counts.
    // Stage 1 also proves each job's ranges (`check_job`) on this same walk
    // instead of a separate pass over every section header.
    let stage = |(file_idx, obj): (usize, &FileRef<'link>)| -> Result<_> {
        // Most input sections do not become copy jobs: collect the jobs and
        // keep exactly those, not a section-count table whose untouched
        // tail still spreads the files' tables over more pages.
        let counts = storage.with_arena(|arena| arena.slice_zeroed::<u32>(nsec));
        let mut out: Vec<StagedJob> = Vec::new();
        let mut file_jobs = Vec::new();
        let mut file_dels = Vec::new();
        // Recording notes every empty section; otherwise only placement
        // candidates can be jobs, and their headers are all this reads.
        let listed = layout.candidates.get(file_idx).copied().flatten().filter(|_| !record);
        debug_assert!(bald_layout_placement::candidates_cover(&layout.placements[file_idx], listed));
        for shndx in bald_layout_placement::Candidates::new(listed, obj.sections.len()) {
            let shdr = &obj.sections[shndx];
            let p = &layout.placements[file_idx].at(shndx);
            let Some(output_section) = p.out_sec.output_section() else {
                continue;
            };
            if layout.only.is_some_and(|only| !only.get(output_section.index()).is_some_and(|&built| built)) {
                continue;
            }
            if record && shdr.sh_size == 0 {
                file_jobs.push(SectionCopyRecord::unwritten(shndx));
            }
            if shdr.sh_type == SHT_NOBITS {
                // A NOBITS input can share a PROGBITS output with code.
                // It occupies bytes without a copy job. Never pad over it.
                if shdr.sh_size > 0
                    && layout
                        .outsecs
                        .get(output_section.index())
                        .is_some_and(|s| !s.is_nobits() && s.flags & bald_elf_types::SHF_EXECINSTR != 0)
                {
                    missing_code.store(true, Ordering::Relaxed);
                }
                continue;
            }
            // A folded placement aliases its representative's range.
            // The representative's job writes the bytes.
            if shdr.sh_size == 0
                || (!layout.icf_folded.is_empty()
                    && layout.icf_folded.contains(&InputSectionId::from_usize_unchecked(file_idx, shndx)))
            {
                continue;
            }
            let osec = layout
                .outsecs
                .get(output_section.index())
                .internal_context("internal error: copy-job placement references missing output section")?;
            if osec.is_nobits() || osec.ignores_input_contents() {
                if record && osec.is_nobits() {
                    file_jobs.push(SectionCopyRecord::unwritten(shndx));
                }
                continue;
            }
            // A compressed .debug_* section's bytes come from its pre-built
            // blob (memcpy'd in content_side), not from per-input-section
            // copy jobs — skip them so nothing writes the uncompressed image.
            if osec.flags & SHF_COMPRESSED != 0 {
                continue;
            }
            let section_id = InputSectionId::from_usize_unchecked(file_idx, shndx);
            check_job(obj, section_id, p, osec, layout.deletions)?;
            let out_off = osec.offset + p.offset;
            // riscv relaxation shrinks the copied span (0 elsewhere).
            let size = obj.section_geometry(shndx).0
                - layout.deletions.total(InputSectionId::from_usize_unchecked(file_idx, shndx));
            // A section whose bytes are all deleted (a merged `.ARM.exidx`
            // entry) copies nothing, and its empty range shares an offset
            // with whatever the table places next, which may come earlier
            // in this file's order than it: copy jobs must be in output
            // order, so it gets none. Its record still notes the placement.
            stage_copy(&mut out, counts, shndx, output_section, out_off, size);
            if record {
                let section = SectionId::from_usize_unchecked(shndx);
                file_jobs.push(SectionCopyRecord::new(section, out_off.get(), size));
                let input = InputSectionId::from_usize_unchecked(file_idx, shndx);
                file_dels.extend(
                    layout
                        .deletions
                        .ranges(input)
                        .iter()
                        .map(|&(start, len)| SectionDeletion::new(section, start, len)),
                );
            }
        }
        let folded = if record { folded_comdats(file_idx, obj, layout.icf_folded) } else { Vec::new() };
        let out = storage.with_arena(|arena| arena.copy_slice(&out));
        Ok(((out, &counts[..]), (obj.cache_record, file_jobs, file_dels, folded)))
    };
    let staged: Result<Vec<_>> = if rayon::current_num_threads() == 1 {
        files.iter().enumerate().map(stage).collect()
    } else {
        par.iter(files).enumerate().map(stage).collect()
    };
    let (per_file, placements): (Vec<_>, Vec<_>) = staged?.into_iter().unzip();
    if record {
        cache::record_placements(cache_session, placements);
    }
    let validated = ValidatedJobInputs;
    // Stage 2: totals per output section, group order, and each file's start
    // slot within each group.
    // Chunks of files sum their counts in parallel.
    let files_per_chunk = per_file.len().div_ceil(rayon::current_num_threads() * 2).max(256);
    let chunk_totals: Vec<Vec<u32>> = par
        .chunks(&per_file, files_per_chunk)
        .map(|chunk| {
            let mut totals = vec![0u32; nsec];
            for (_, counts) in chunk {
                add_counts(&mut totals, counts);
            }
            totals
        })
        .collect();
    let mut totals = vec![0u32; nsec];
    for chunk in &chunk_totals {
        add_counts(&mut totals, chunk);
    }
    let (spans, mut base, total_jobs) = section_spans(&totals, |section| layout.outsecs[section].offset);
    // starts[file * nsec + outsec]: where this file's run for that section
    // begins. Files are walked in command-line order so the runs concatenate
    // in file order, matching the serial build.
    let mut starts = vec![0u32; starts_len];
    let chunk_bases: Vec<Vec<u32>> = chunk_totals.iter().map(|chunk| chunk_start(&mut base, chunk)).collect();
    par.chunks_mut(&mut starts[..per_file.len() * nsec], (files_per_chunk * nsec).max(1))
        .zip(par.chunks(&per_file, files_per_chunk))
        .zip(chunk_bases)
        .for_each(|((rows, chunk), mut base)| {
            for (row, (_, counts)) in rows.chunks_mut(nsec.max(1)).zip(chunk) {
                file_starts(row, &mut base, counts);
            }
        });
    // Stage 3: scatter into the flat list. Each file writes a disjoint set of
    // slots (the prefix sums make that so), and every slot in 0..total_jobs is
    // written exactly once, so the vector is fully initialized on return.
    let mut jobs = UninitVec::<Job>::new(total_jobs);
    let job_out = jobs.writer();
    let make_job = |file_index: usize, staged: StagedJob| -> Job {
        let output_section = &layout.outsecs[staged.outsec];
        let section_index = staged.shndx.index();
        let section = InputSectionId::new(bald_input_types::FileId::from_usize_unchecked(file_index), staged.shndx);
        let output_offset = staged.out_off.resolve(|| {
            let placement = &layout.placements[file_index].at(section_index);
            (output_section.offset + placement.offset).get()
        });
        let size = staged
            .size
            .resolve(|| files[file_index].section_geometry(section_index).0 - layout.deletions.total(section));
        Job {
            section,
            output: validated.output_range(output_offset, size),
            addr: output_section.addr + (FileOffset::new(output_offset) - output_section.offset),
        }
    };
    let scatter = |f: usize, list: &[StagedJob], cur: &mut [u32]| {
        scatter_file(list, cur, |slot, staged| {
            let job = make_job(f, staged);
            // SAFETY: the prefix sums give this file a separate run per section.
            unsafe { job_out.write(slot, job) };
        });
    };
    if in_place_cursors {
        // Reuse the prefix table as each file's mutable cursors rather
        // than allocate a copy of its row per object.
        let rows = par.chunks_mut(&mut starts[..per_file.len() * nsec], nsec.max(1));
        par.iter(&per_file).zip(rows).enumerate().for_each(|(f, ((list, _), cur))| scatter(f, list, cur));
    } else {
        par.iter(&per_file).enumerate().for_each(|(f, (list, _))| {
            scatter(f, list, &mut starts[f * nsec..(f + 1) * nsec].to_vec());
        });
    }
    // SAFETY: the section/file prefix sums partition every slot below
    // `total_jobs`, and each staged job advances exactly one cursor.
    let jobs = unsafe { jobs.assume_init() };
    Ok((jobs, spans, !missing_code.into_inner()))
}

/// Keep one record per real contribution when a dense prefix matrix is wasteful.
fn build_sparse_jobs(
    par: &Par,
    cache_session: cache::CacheRecorder<'_>,
    files: &[FileRef<'_>],
    layout: JobLayout<'_, '_>,
    validated: ValidatedJobInputs,
    record: bool,
) -> (Vec<Job>, Vec<JobSpan>) {
    let per_file: Vec<Vec<(OutputSectionId, Job)>> = par
        .iter(files)
        .enumerate()
        .map(|(fi, object)| {
            let mut jobs = Vec::new();
            let mut records = Vec::new();
            let mut deletions = Vec::new();
            for (si, section) in object.sections.iter().enumerate() {
                let placement = &layout.placements[fi].at(si);
                let Some(output_id) = placement.out_sec.output_section() else {
                    continue;
                };
                let output = &layout.outsecs[output_id];
                let input = InputSectionId::from_usize_unchecked(fi, si);
                if section.sh_type == SHT_NOBITS
                    || section.sh_size == 0
                    || output.is_nobits()
                    || output.ignores_input_contents()
                    || output.flags & SHF_COMPRESSED != 0
                    || layout.icf_folded.contains(&input)
                {
                    continue;
                }
                let offset = output.offset + placement.offset;
                let size = object.section_geometry(si).0 - layout.deletions.total(input);
                // As in the dense path: wholly deleted bytes get no job.
                if let Some(size) = NonZeroU64::new(size) {
                    jobs.push((
                        output_id,
                        Job {
                            section: input,
                            output: validated.output_range(offset.get(), size),
                            addr: output.addr + placement.offset,
                        },
                    ));
                }
                if record {
                    let section = SectionId::from_usize_unchecked(si);
                    records.push(SectionCopyRecord::new(section, offset.get(), size));
                    deletions.extend(
                        layout
                            .deletions
                            .ranges(input)
                            .iter()
                            .map(|&(start, len)| SectionDeletion::new(section, start, len)),
                    );
                }
            }
            if record && !records.is_empty() {
                cache::record_jobs(cache_session, object.cache_record, records, deletions);
            }
            if record && !layout.icf_folded.is_empty() {
                record_folded_comdats(cache_session, fi, object, layout.icf_folded);
            }
            jobs
        })
        .collect();
    let count: usize = per_file.iter().map(Vec::len).sum();
    let mut grouped = Vec::with_capacity(count);
    for mut jobs in per_file {
        grouped.append(&mut jobs);
    }
    // Stable order inside a section is input-file order then input-section order,
    // exactly as in the dense prefix/scatter path.
    par.sort_unstable_by_key(&mut grouped, |(output, job)| {
        (layout.outsecs[*output].offset, output.index(), job.section.file().index(), job.section.section().index())
    });
    let mut spans = Vec::new();
    let mut begin = 0;
    while begin < grouped.len() {
        let output = grouped[begin].0;
        let mut end = begin + 1;
        while end < grouped.len() && grouped[end].0 == output {
            end += 1;
        }
        spans.push(JobSpan::new(output, begin as u32, (end - begin) as u32));
        begin = end;
    }
    (grouped.into_iter().map(|(_, job)| job).collect(), spans)
}

#[derive(Clone, Copy)]
/// Proof that every job built under it passed `check_job`.
struct ValidatedJobInputs;

impl ValidatedJobInputs {
    #[inline]
    fn output_range(self, start: u64, len: NonZeroU64) -> OutputRange {
        let len = len.get();
        debug_assert!(usize::try_from(start).is_ok());
        debug_assert!(usize::try_from(len).is_ok());
        OutputRange::within(start as usize, len as usize, usize::MAX).expect("a checked job's range overflows")
    }
}

/// The whole-link checks behind `ValidatedJobInputs`; each materialized job
/// must also pass `check_job`. Returns the prefix-table length.
fn check_job_tables(files: &[FileRef<'_>], layout: JobLayout<'_, '_>) -> Result<usize> {
    if files.len() > u32::MAX as usize {
        bail!("too many input files for copy jobs");
    }
    if layout.outsecs.len() > u32::MAX as usize {
        bail!("too many output sections for copy jobs");
    }
    if layout.placements.len() != files.len() {
        return Err(bald_error::internal("internal error: input files and placement tables differ in length"));
    }
    let mut total_sections = 0usize;
    for (file_index, object) in files.iter().enumerate() {
        let placements = &layout.placements[file_index];
        if placements.len() != object.sections.len() {
            return Err(bald_error::internal("internal error: input sections and placements differ in length"));
        }
        total_sections =
            total_sections.checked_add(object.sections.len()).context("input-section count overflows address space")?;
    }
    if total_sections > u32::MAX as usize {
        bail!("too many input sections for copy jobs");
    }
    let starts_len =
        files.len().checked_mul(layout.outsecs.len()).context("copy-job prefix table size overflows address space")?;
    Ok(starts_len)
}

/// Prove one materialized job's input and output ranges fit, so its output
/// range can be built unchecked.
#[inline]
fn check_job(
    object: &ObjectFile<'_>,
    section_id: InputSectionId,
    placement: &Placement,
    output: &OutputSection,
    deletions: &Deletions,
) -> Result<()> {
    let size = object
        .section_geometry(section_id.section().index())
        .0
        .checked_sub(deletions.total(section_id))
        .internal_context("internal error: relaxed bytes exceed input section size")?;
    let relative_end =
        placement.offset.checked_add(size).internal_context("internal error: copy-job placement range overflows")?;
    if relative_end > output.size {
        return Err(bald_error::internal("internal error: copy job extends outside its output section"));
    }
    let output_end =
        output.offset.checked_add(relative_end).internal_context("internal error: copy-job output range overflows")?;
    usize::try_from(output.offset).map_err(|e| int_context(e, "copy-job output offset exceeds address space"))?;
    usize::try_from(output_end).map_err(|e| int_context(e, "copy-job output end exceeds address space"))?;
    output.addr.checked_add(placement.offset).internal_context("internal error: copy-job address overflows")?;
    Ok(())
}

/// `check_job_tables` and `check_job` for every job, before building any.
fn validate_job_inputs(par: &Par, files: &[FileRef<'_>], layout: JobLayout<'_, '_>) -> Result<ValidatedJobInputs> {
    check_job_tables(files, layout)?;
    par.iter(files).enumerate().try_for_each(|(file_index, object)| -> Result<()> {
        let placements = &layout.placements[file_index];
        for (section_index, (section, placement)) in object.sections.iter().zip(placements.iter()).enumerate() {
            let Some(output_id) = placement.out_sec.output_section() else {
                continue;
            };
            let output = layout
                .outsecs
                .get(output_id.index())
                .internal_context("internal error: copy-job placement references missing output section")?;
            if section.sh_type == SHT_NOBITS
                || section.sh_size == 0
                || output.is_nobits()
                || output.ignores_input_contents()
                || output.flags & SHF_COMPRESSED != 0
                || (!layout.icf_folded.is_empty()
                    && layout.icf_folded.contains(&InputSectionId::from_usize_unchecked(file_index, section_index)))
            {
                continue;
            }
            let section_id = InputSectionId::from_usize_unchecked(file_index, section_index);
            check_job(object, section_id, &placement, output, layout.deletions)?;
        }
        Ok(())
    })?;
    Ok(ValidatedJobInputs)
}

fn folded_comdats(
    file_index: usize,
    object: FileRef<'_>,
    folded: &bald_folded_sections::FoldedSections,
) -> Vec<SectionId> {
    if folded.is_empty() {
        return Vec::new();
    }
    (object.comdat_groups.iter())
        .flat_map(|group| group.members.iter().copied())
        .filter(|section| folded.contains(&InputSectionId::from_usize_unchecked(file_index, section.index())))
        .collect()
}

/// Folded COMDATs still feed ICF, unlike discarded duplicate COMDAT copies.
/// Keep ordinary folded sections on their existing ICF drift proof path.
pub fn record_folded_comdats(
    cache: cache::CacheRecorder<'_>,
    file_index: usize,
    object: FileRef<'_>,
    folded: &bald_folded_sections::FoldedSections,
) {
    let sections = folded_comdats(file_index, object, folded);
    if !sections.is_empty() {
        cache.record_opaque(object.cache_record, sections);
    }
}

#[test]
fn staged_length_only_recomputes_large_copies() {
    for size in [1, u64::from(u32::MAX) - 1, u64::from(u32::MAX), 1 << 33] {
        let staged = CopyLength::new(NonZeroU64::new(size).unwrap());
        let mut called = false;
        assert_eq!(
            staged
                .resolve(|| {
                    called = true;
                    size
                })
                .get(),
            size
        );
        assert_eq!(called, size >= u64::from(u32::MAX));
    }
}

#[repr(transparent)]
#[derive(Clone, Copy)]
struct InlineU32(u32);

impl InlineU32 {
    const RECOMPUTE: Self = Self(u32::MAX);

    #[inline]
    fn new(value: u64) -> Self {
        u32::try_from(value).map_or(Self::RECOMPUTE, Self)
    }

    #[inline]
    fn resolve(self, recompute: impl FnOnce() -> u64) -> u64 {
        if self.0 == Self::RECOMPUTE.0 { recompute() } else { u64::from(self.0) }
    }
}

#[derive(Clone, Copy)]
struct StagedJob {
    shndx: SectionId,
    out_off: InlineU32,
    size: CopyLength,
    outsec: OutputSectionId,
}
const _: [(); 16] = [(); std::mem::size_of::<StagedJob>()];

#[inline(always)]
fn stage_copy(
    out: &mut Vec<StagedJob>,
    counts: &mut [u32],
    shndx: usize,
    output_section: OutputSectionId,
    out_off: FileOffset,
    size: u64,
) {
    if let Some(size) = NonZeroU64::new(size) {
        out.push(StagedJob {
            shndx: SectionId::from_usize_unchecked(shndx),
            // The routed outputs are below 4 GiB. Preserve the
            // general ELF case with a recompute sentinel instead of
            // widening every one of a million ordinary records.
            out_off: InlineU32::new(out_off.get()),
            // Preserve support for enormous ELF sections without
            // making every ordinary staged job carry eight-byte size.
            // The sentinel is recomputed once during scatter.
            size: CopyLength::new(size),
            outsec: output_section,
        });
        counts[output_section.index()] += 1;
    }
}

#[inline(always)]
fn add_counts(totals: &mut [u32], counts: &[u32]) {
    let totals = &mut totals[..counts.len()];
    for i in 0..counts.len() {
        totals[i] += counts[i];
    }
}

#[inline(always)]
fn sort_sections(order: &mut [OutputSectionId], key: impl FnMut(&OutputSectionId) -> FileOffset) {
    order.sort_unstable_by_key(key);
}

#[inline(always)]
fn section_spans(totals: &[u32], offset: impl Fn(OutputSectionId) -> FileOffset) -> (Vec<JobSpan>, Vec<u32>, usize) {
    let nsec = totals.len();
    let mut order: Vec<OutputSectionId> =
        (0..nsec).filter(|&i| totals[i] > 0).map(OutputSectionId::from_usize_unchecked).collect();
    sort_sections(&mut order, |&section| offset(section));
    // Per-outsec base slot; unreached sections keep 0 and are never scattered.
    let mut base = vec![0u32; nsec];
    let (spans, total_jobs) = lay_out(&order, totals, &mut base);
    (spans, base, total_jobs as usize)
}

/// Give the sections consecutive spans in this order.
#[inline(always)]
fn lay_out(order: &[OutputSectionId], totals: &[u32], base: &mut [u32]) -> (Vec<JobSpan>, u32) {
    let mut spans = Vec::with_capacity(order.len());
    let mut cursor = 0;
    for &section in order {
        let count = totals[section.index()];
        base[section.index()] = cursor;
        spans.push(JobSpan::new(section, cursor, count));
        cursor += count;
    }
    (spans, cursor)
}

#[inline(always)]
fn chunk_start(base: &mut [u32], chunk: &[u32]) -> Vec<u32> {
    let start = base.to_vec();
    add_counts(base, chunk);
    start
}

#[inline(always)]
fn file_starts(row: &mut [u32], base: &mut [u32], counts: &[u32]) {
    let row = &mut row[..counts.len()];
    let base = &mut base[..counts.len()];
    for i in 0..counts.len() {
        let start = base[i];
        row[i] = start;
        base[i] = start + counts[i];
    }
}

#[inline(always)]
fn scatter_file(list: &[StagedJob], cur: &mut [u32], mut emit: impl FnMut(usize, StagedJob)) {
    for &staged in list {
        let slot = &mut cur[staged.outsec.index()];
        let index = *slot as usize;
        *slot += 1;
        emit(index, staged);
    }
}

#[test]
fn empty_chunk_keeps_the_next_files_positions() {
    // One file per chunk. The middle file loses its only contribution.
    let mut chunks = [Vec::new(), Vec::new(), Vec::new()];
    let mut counts = [[0; 3]; 3];
    let mut totals = [0; 3];
    for (f, entries) in [&[(0, 1), (2, 4), (0, 3)][..], &[(1, 0)], &[(2, 2), (0, 7)]].into_iter().enumerate() {
        for (i, &(section, size)) in entries.iter().enumerate() {
            let section = OutputSectionId::from_usize_unchecked(section);
            stage_copy(&mut chunks[f], &mut counts[f], i, section, FileOffset::new(0), size);
        }
        add_counts(&mut totals, &counts[f]);
    }
    let (spans, mut base, total) = section_spans(&totals, |s| FileOffset::new(64 - s.index() as u64));
    assert_eq!(total, 5);
    assert_eq!(spans.len(), 2);
    assert_eq!(spans[0].range(), 0..2);
    assert_eq!(spans[1].range(), 2..5);
    let mut starts = counts.map(|row| {
        let mut local = chunk_start(&mut base, &row);
        let mut start = [0; 3];
        file_starts(&mut start, &mut local, &row);
        start
    });
    let mut emitted = [None; 5];
    for f in [2, 0, 1] {
        scatter_file(&chunks[f], &mut starts[f], |i, job| {
            assert!(emitted[i].replace((f, job.shndx.index())).is_none());
        });
    }
    assert_eq!(emitted, [(0, 1), (2, 0), (0, 0), (0, 2), (2, 1)].map(Some));
}
