use anyhow::{Context, Result};
use bald_address_domains::FileOffset;
use bald_error::InternalErrorExt as _;
use bald_error::implementation::integer_context as int_context;
use bald_output_prepare_ranges::{clear, nested, nested::NestedRanges};
#[cfg(target_os = "linux")]
use memmap2::Advice;
use memmap2::MmapMut;
#[cfg(target_os = "linux")]
use nix::{
    errno::Errno,
    fcntl::{FallocateFlags, fallocate},
};
use rayon::prelude::*;
use std::path::Path;

use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_output_apply_types::{Job, JobGap, JobSpan};
use bald_output_build::{JobLayout, build_jobs_with_coverage};
use bald_output_io::{OutputTransaction, open_output};
use bald_output_populate_write::{Plan, PopulatingMap};
use bald_output_prepopulate::LayoutPrepopulate;

const POPULATE_AVAILABLE: bool = cfg!(target_os = "linux");

/// For small kernels, setting up two threads costs more CPU time than
/// faulting and unmapping the output on the writing thread.
#[inline]
pub fn small_device_image(arch: bald_elf_types::Arch, bytes: u64) -> bool {
    arch == bald_elf_types::Arch::Amdgpu && bytes <= 512 << 10
}

fn single_worker_cpu() -> bool {
    #[cfg(target_os = "linux")]
    if rayon::current_thread_index().is_some() && rayon::current_num_threads() == 1 {
        // Count set bits directly. Iterating over every possible CPU is
        // especially expensive for the one-CPU masks this path handles.
        return rustix::thread::sched_getaffinity(None).is_ok_and(|mask| mask.count() == 1);
    }
    false
}

pub struct OpenPlanRequest<'a, 'link> {
    pub storage: &'link LinkStorage,
    pub output_transaction: &'a OutputTransaction,
    pub cache: bald_input_cache_state::CacheRecorder<'link>,
    pub path: &'a Path,
    pub files: &'a [FileRef<'link>],
    pub job_layout: JobLayout<'a, 'link>,
    pub merge_writes: &'a bald_layout_merge_types::MergeWritePlan<'link>,
    pub file_data_end: u64,
    pub prepared_output: Option<LayoutPrepopulate>,
    pub streaming: Option<bald_output_policy::output::StreamingWriteRoute>,
    /// `--incremental` on x86: no-op padding restarts at each `.text`
    /// slot's end, where a patch refills it from (see `write_code_fill`).
    pub slots: bool,
}

pub struct OpenPlan {
    pub output: Result<OpenedOutput>,
    pub jobs: Vec<Job>,
    pub spans: Vec<JobSpan>,
    /// Input coverage reported by [`build_jobs_with_coverage`].
    pub covers_code: bool,
    pub job_gaps: Vec<JobGap>,
    pub upfront: Vec<(u64, u64)>,
    /// Reused-output padding in executable sections that no job's own gap
    /// reaches (it lies beside a nested section): code fill, as fresh.
    pub upfront_code: Vec<(u64, u64)>,
}

/// An opened output, with the mapping its preparation made, if any.
pub struct OpenedOutput {
    pub file: std::fs::File,
    pub reused: bool,
    pub prepared_map: Option<MmapMut>,
}

pub fn open_and_plan(par: &bald_par::Par, request: OpenPlanRequest<'_, '_>) -> Result<OpenPlan> {
    let OpenPlanRequest {
        output_transaction,
        storage,
        cache,
        path,
        files,
        job_layout,
        merge_writes,
        file_data_end,
        prepared_output,
        streaming,
        slots,
    } = request;
    // A preparation whose reservation failed hands back nothing.
    let prepared = prepared_output.map(|prepared| prepared.finish(output_transaction)).transpose().map(Option::flatten);
    let output = match prepared {
        Ok(Some((file, map, reused))) => Ok(OpenedOutput { file, reused, prepared_map: Some(map) }),
        Ok(None) => open_output(path, output_transaction).map(|(file, reused)| OpenedOutput {
            file,
            reused,
            prepared_map: None,
        }),
        Err(error) => Err(error),
    };
    let reused = output.as_ref().is_ok_and(|output| output.reused);
    let (mut jobs, spans, covers_code) = if reused || streaming.is_some() {
        let in_place = streaming.is_some_and(|route| !route.giant);
        build_jobs_with_coverage::<true>(par, storage, cache, files, job_layout, in_place)?
    } else {
        (Vec::new(), Vec::new(), false)
    };
    // Filled in parallel: one thread wrote ruff's 1.5 MB of them first.
    let mut job_gaps: Vec<JobGap> =
        if reused { par.into_iter(0..jobs.len()).map(|_| JobGap::new(0)).collect() } else { Vec::new() };
    let mut upfront = Vec::new();
    let mut upfront_code = Vec::new();
    // Sections a script nested inside another (linker-made sections a
    // pattern claimed) are written by their own writers: padding fills
    // around the copy jobs must leave them alone. So are the linker's
    // contents beside inputs in a section of their name; like nested
    // sections they are cleared up front (a build ID is computed over its
    // zeroed descriptor).
    let nested = if reused {
        let mut nested = nested_ranges(job_layout.outsecs);
        for &(section, start, end) in job_layout.linker_contents {
            // NOBITS hosts (GNU's copy slots at the start of .bss) have no file bytes.
            if job_layout.outsecs[section].is_nobits() {
                continue;
            }
            let offset = job_layout.outsecs[section].offset;
            let contents = ((offset + start).get(), (offset + end).get());
            nested.push(contents);
        }
        // So are a script's data commands in code: no-op padding restarts
        // after `BYTE(1)` as in a fresh output.
        for write in job_layout.script_writes {
            let output = &job_layout.outsecs[write.out_sec];
            if output.flags & bald_elf_types::SHF_EXECINSTR == 0
                || bald_elf_code_fill::traps(job_layout.lld, &output.name)
                || write.pattern.is_empty() && write.len != 0
            {
                continue;
            }
            let start = output.offset + write.offset;
            let contents = (start.get(), (start + write.len).get());
            nested.push(contents);
        }
        NestedRanges::new(nested).internal_context("internal error: reversed nested output range")?
    } else {
        NestedRanges::default()
    };
    // Each section's jobs in output order: checked for all sections in one
    // pass (per section, ruff's 19 parallel checks waited on each other).
    let sorted: Vec<bool> = par
        .iter(&spans)
        .map(|span| {
            jobs.get(span.range())
                .is_none_or(|jobs| jobs.windows(2).all(|pair| pair[0].output.start() <= pair[1].output.start()))
        })
        .collect();
    for (span, sorted) in spans.iter().zip(sorted) {
        let section_jobs =
            jobs.get_mut(span.range()).internal_context("internal error: copy-job span exceeds the job table")?;
        if !sorted {
            // ClickHouse orders a million jobs: sorting them on one thread
            // took 13 ms.
            bald_bucket_sort::sort_slice_by_key(par, section_jobs, |job| job.output.start() as u64);
        }
    }
    if reused {
        // Every section's gaps in one pass, a chunk of at most `GAP_CHUNK`
        // jobs per task, each starting from the job before it (ruff's 188K
        // jobs took 1.1 ms on one thread while the pool waited).
        struct Section {
            start: GapState,
            end: usize,
            slotted: bool,
            code: bool,
        }
        let mut sections = Vec::with_capacity(spans.len());
        let mut tasks: Vec<(usize, &[Job], &mut [JobGap], GapState)> = Vec::new();
        let mut rest = job_gaps.as_mut_slice();
        let mut at = 0;
        for (index, span) in spans.iter().enumerate() {
            let range = span.range();
            let output = &job_layout.outsecs[span.output_section];
            let previous_end = usize::try_from(output.offset)
                .map_err(|error| int_context(error, "output-section offset exceeds address space"))?;
            let output_end = output
                .offset
                .checked_add(output.size)
                .and_then(|end| usize::try_from(end).ok())
                .context("output-section end exceeds address space")?;
            let slotted =
                slots && output.flags & bald_elf_types::SHF_EXECINSTR != 0 && output.name.starts_with(b".text");
            let start = GapState { previous_end, slot_end: None };
            sections.push(Section {
                start,
                end: output_end,
                slotted,
                code: output.flags & bald_elf_types::SHF_EXECINSTR != 0,
            });
            if range.start != at {
                return Err(bald_error::internal("internal error: copy-job spans are not consecutive"));
            }
            let (gaps, tail) = std::mem::take(&mut rest).split_at_mut(range.len());
            rest = tail;
            at = range.end;
            let section_jobs = &jobs[range];
            for (chunk, (jobs, gaps)) in section_jobs.chunks(GAP_CHUNK).zip(gaps.chunks_mut(GAP_CHUNK)).enumerate() {
                let state = match chunk.checked_mul(GAP_CHUNK).and_then(|first| first.checked_sub(1)) {
                    None => start,
                    Some(before) => GapState::after(&section_jobs[before], slotted),
                };
                tasks.push((index, jobs, gaps, state));
            }
        }
        let planned: Vec<PlannedChunk> = par
            .into_iter(tasks)
            .with_max_len(1)
            .map(|(index, jobs, gaps, state)| {
                let mut pieces = Vec::new();
                plan_gaps(jobs, gaps, state, (sections[index].slotted, &nested), &mut pieces)
                    .map(|end| (index, pieces, end))
            })
            .collect::<Result<_>>()?;
        let mut planned = planned.into_iter().peekable();
        for (index, (span, section)) in spans.iter().zip(&sections).enumerate() {
            let pieces_to = if section.code { &mut upfront_code } else { &mut upfront };
            let mut end = section.start;
            while let Some((_, pieces, state)) = planned.next_if(|(task, ..)| *task == index) {
                pieces_to.extend(pieces);
                end = state;
            }
            let (previous_end, slot_end, output_end) = (end.previous_end, end.slot_end, section.end);
            if let Some(last) = job_gaps[..span.range().end].last_mut() {
                if output_end < previous_end {
                    return Err(bald_error::internal("internal error: copy job exceeds its output section"));
                }
                let mut trailing = 0;
                padding((previous_end, slot_end, output_end), &nested, |(from, to)| {
                    if from == previous_end as u64 {
                        trailing = to - from;
                    } else {
                        pieces_to.push((from, to));
                    }
                });
                last.set_trailing(
                    u32::try_from(trailing)
                        .map_err(|error| int_context(error, "reused output gap exceeds the supported 4 GiB limit"))?,
                );
            }
        }
    }
    if reused {
        let mut cursor = 0;
        for span in &spans {
            let output = job_layout
                .outsecs
                .get(span.output_section.index())
                .internal_context("internal error: copy span references missing output section")?;
            if output.offset > FileOffset::new(cursor) {
                upfront.push((cursor, output.offset.get()));
            }
            let end = (output.offset.checked_add(output.size))
                .internal_context("internal error: output-section range overflows")?;
            cursor = cursor.max(end.get());
        }
        // The tail writer starts at the aligned symbol-table offset. Clear
        // the intervening padding too: reused files otherwise retain old
        // bytes there, which also makes the content build ID nondeterministic.
        let tail_start = file_data_end.checked_add(7).context("output tail alignment overflows")? & !7;
        if tail_start > cursor {
            upfront.push((cursor, tail_start));
        }
        // A nested section's writer need not store every byte of it (the
        // reserved .got.plt words): start it from zeros, as a fresh file.
        upfront.extend(nested.into_ranges());
        // A contiguous retained merge stream overwrites every byte in its
        // range. Omit that range from synthetic-section clearing; ordinary
        // copy padding remains fused with the existing per-job writers.
        let covered = merge_writes
            .groups()
            .iter()
            .filter_map(|group| {
                let section = &job_layout.outsecs[group.outsec];
                if section.flags & bald_elf_types::SHF_COMPRESSED != 0 {
                    return None;
                }
                let (start, end) = group.contiguous_range()?;
                Some(((section.offset + u64::from(start)).get(), (section.offset + u64::from(end)).get()))
            })
            .collect();
        upfront = subtract_covered(upfront, covered);
        upfront_code.sort_unstable();
    }
    Ok(OpenPlan { output, jobs, spans, covers_code, job_gaps, upfront, upfront_code })
}

/// A planned chunk: its section's index, the ranges it clears up front and
/// the state after its last job.
type PlannedChunk = (usize, Vec<(u64, u64)>, GapState);

/// Reused-output jobs per gap-planning task.
const GAP_CHUNK: usize = 4096;

/// Where the gap before the next reused-output job starts: the previous
/// job's end, and where its slot ends if inside that gap.
#[derive(Clone, Copy)]
struct GapState {
    previous_end: usize,
    slot_end: Option<usize>,
}

impl GapState {
    /// The state after `job`, as [`plan_gaps`] leaves it.
    fn after(job: &Job, slotted: bool) -> Self {
        let (start, previous_end) = (job.output.start(), job.output.end());
        let slot_end = slotted
            .then(|| start + bald_incremental_slots::incremental_slot_of(job.output.len() as u64) as usize)
            .filter(|&end| end > previous_end);
        Self { previous_end, slot_end }
    }
}

/// The ranges of padding from the end of a job to `end`, in order: a fresh
/// output's no-ops restart at the end of the job's slot (`split`) and after
/// what a script or the linker writes there (`nested`).
fn padding(
    (start, split, end): (usize, Option<usize>, usize),
    nested: &NestedRanges,
    mut emit: impl FnMut((u64, u64)),
) {
    let split = split.filter(|split| (start..end).contains(split)).map(|split| split as u64);
    nested.uncovered(start as u64, end as u64, |(from, to)| match split.filter(|&split| from < split && split < to) {
        Some(split) => {
            emit((from, split));
            emit((split, to));
        }
        None => emit((from, to)),
    });
}

/// Plan the leading gaps of `jobs` (sorted, in one output section) into
/// `gaps`, from `state`, pushing the ranges cleared up front to `pieces_to`
/// in job order.
fn plan_gaps(
    jobs: &[Job],
    gaps: &mut [JobGap],
    mut state: GapState,
    (slotted, nested): (bool, &NestedRanges),
    pieces_to: &mut Vec<(u64, u64)>,
) -> Result<GapState> {
    for (job, gap) in jobs.iter().zip(gaps) {
        let GapState { previous_end, slot_end } = state;
        let start = job.output.start();
        if start < previous_end {
            return Err(bald_error::internal("internal error: reused copy jobs overlap"));
        }
        let mut leading = 0;
        padding((previous_end, slot_end, start), nested, |(from, to)| {
            if to == start as u64 {
                leading = to - from;
            } else {
                pieces_to.push((from, to));
            }
        });
        *gap = JobGap::new(
            u32::try_from(leading)
                .map_err(|error| int_context(error, "reused output gap exceeds the supported 4 GiB limit"))?,
        );
        state = GapState::after(job, slotted);
    }
    Ok(state)
}

// The file ranges of the sections lying inside another section's. A script's
// `(COPY)` section is not loaded, but can hold the linker's tables too.
fn nested_ranges(outsecs: &[bald_layout_merge_types::OutputSection]) -> Vec<(u64, u64)> {
    let mut ranges: Vec<(u64, u64)> = outsecs
        .iter()
        .filter(|o| !o.is_nobits() && o.size != 0)
        .map(|o| (o.offset.get(), (o.offset + o.size).get()))
        .collect();
    ranges.sort_unstable_by_key(|&(start, end)| (start, std::cmp::Reverse(end)));
    let mut nested = Vec::new();
    let mut host_end = 0;
    for (start, end) in ranges {
        if end <= host_end {
            nested.push((start, end));
        } else {
            host_end = end;
        }
    }
    nested
}

/// Remove fully owned writer ranges after the final image policy is known.
pub fn subtract_covered(clear: Vec<(u64, u64)>, mut covered: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    let merged = nested::coalesce(clear);
    covered.sort_unstable();
    let mut result = Vec::new();
    clear::subtract_sorted(merged, &covered, |piece| result.push(piece));
    result
}

/// Padding beyond which a mostly empty image is left sparse.
const SPARSE_PADDING: u64 = 256 << 20;

pub fn section_file_bytes(outsecs: &[bald_layout_merge_types::OutputSection]) -> u64 {
    (outsecs.iter()).filter(|section| !section.is_nobits()).fold(0, |bytes, section| bytes.saturating_add(section.size))
}

/// Allocate what a fresh output's sections and its tables at `tail` store,
/// leaving the padding between them unallocated (an `--incremental` link's
/// room after its debug sections). Without it every first store to a page
/// allocates its block under the inode's lock.
/// A file system without the room fails the link here, before stores to
/// the mapped output would fault on blocks it cannot have.
pub fn allocate_sections(
    file: &std::fs::File,
    outsecs: &[bald_layout_merge_types::OutputSection],
    tail: (u64, u64),
) -> Result<()> {
    #[cfg(target_os = "linux")]
    if bald_output_policy::output::PRODUCTION.late_fallocate(false, false, tail.1)
        && bald_output_prepopulate::prepopulate_supported_on_file_system(file)
    {
        let stored = outsecs.iter().filter(|section| !section.is_nobits() && section.size != 0);
        let mut ranges: Vec<(u64, u64)> = stored
            .map(|section| (section.offset.get(), section.offset.get().saturating_add(section.size)))
            .chain([tail])
            .collect();
        ranges.sort_unstable();
        // Alignment is no padding worth a call: ranges a megabyte apart are.
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (start, end) in ranges {
            match merged.last_mut() {
                Some(last) if start <= last.1.saturating_add(1 << 20) => last.1 = last.1.max(end),
                _ => merged.push((start, end)),
            }
        }
        for (start, end) in merged {
            if let (Ok(start), Ok(len)) = (libc::off_t::try_from(start), libc::off_t::try_from(end - start)) {
                check_reservation(fallocate(file, FallocateFlags::empty(), start, len))?;
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (file, outsecs, tail);
    Ok(())
}

/// After a failed `fallocate`: an error if the file system has no room
/// for the output, as stores to its mapping would then fault; any other
/// failure (no support for it) leaves the blocks to be allocated as written.
#[cfg(target_os = "linux")]
fn check_reservation(result: nix::Result<()>) -> Result<()> {
    if let Err(err @ (Errno::ENOSPC | Errno::EDQUOT | Errno::EFBIG)) = result {
        let error = std::io::Error::from(err);
        return Err(anyhow::Error::new(error).context("no room on the file system for the output file"));
    }
    Ok(())
}

pub fn retained_merge_output_bytes(groups: &[bald_layout_merge_types::MergeWriteGroup<'_>]) -> u64 {
    groups.iter().fold(0u64, |bytes, group| {
        let (first, last) = group.first_and_last();
        let span = last.out_off.saturating_add(last.bytes().len() as u32).saturating_sub(first.out_off) as u64;
        bytes.saturating_add(span)
    })
}

pub struct MapRequest<'a> {
    pub compare_reused: bool,
    pub path: &'a Path,
    pub file: &'a std::fs::File,
    pub prepared_map: Option<MmapMut>,
    pub total_size: u64,
    pub symtab_off: u64,
    /// The bytes the image's sections occupy in the file; the rest of
    /// `total_size` is padding the write leaves as holes.
    pub section_bytes: u64,
    pub sparse_output: bool,
    pub reused: bool,
    pub streaming_write: bool,
    pub upfront: &'a [(u64, u64)],
    pub upfront_code: (&'a [(u64, u64)], bald_elf_types::Arch, bool),
    /// What a fresh image stores, sorted (see [`stored_ranges`]): the
    /// preparation faults only these pages. Empty: the whole file.
    pub stored: &'a [(u64, u64)],
    /// A separate debug file to hold the end of the image.
    pub tail: Option<&'a bald_output_split_map::Tail>,
}

/// The file ranges an image of these sections stores: its headers, each
/// section's bytes and the tail tables from `tail`, sorted, with gaps under
/// [`STORED_GAP`] closed. The rest (an `--incremental` link's room after
/// its unwind tables and debug sections) is padding no writer stores to,
/// and a page prepared there is one more to fault, dirty and write out.
pub fn stored_ranges(outsecs: &[bald_layout_merge_types::OutputSection], tail: (u64, u64)) -> Vec<(u64, u64)> {
    let mut ranges: Vec<(u64, u64)> = (outsecs.iter())
        .filter(|section| !section.is_nobits() && section.size != 0)
        .map(|section| (section.offset.get(), section.offset.get().saturating_add(section.size)))
        .chain([(0, 4096), tail])
        .collect();
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        match merged.last_mut() {
            Some(last) if start <= last.1.saturating_add(STORED_GAP) => last.1 = last.1.max(end),
            _ => merged.push((start, end)),
        }
    }
    merged
}

/// Padding narrower than this between stored ranges is prepared with them:
/// the least room a link leaves is 64 KiB.
const STORED_GAP: u64 = 32 << 10;

pub struct MappedOutput {
    pub map: PopulatingMap,
    pub prepared_covers_output: bool,
}

pub fn map_output(par: &bald_par::Par, request: MapRequest<'_>) -> Result<MappedOutput> {
    let MapRequest {
        compare_reused,
        path,
        file,
        prepared_map,
        total_size,
        symtab_off,
        section_bytes,
        sparse_output,
        reused,
        streaming_write,
        upfront,
        upfront_code: (upfront_code, arch, lld),
        stored,
        tail,
    } = request;
    let mapped_len = usize::try_from(total_size).map_err(|e| int_context(e, "output file exceeds address space"))?;
    let content_len = usize::try_from(symtab_off).map_err(|e| int_context(e, "symbol table exceeds address space"))?;
    if content_len > mapped_len {
        return Err(bald_error::internal("internal error: symbol table starts past the output file"));
    }
    let upfront_ranges = reused.then(|| validate_upfront_ranges(upfront, mapped_len)).transpose()?;
    let code_ranges = reused.then(|| validate_upfront_ranges(upfront_code, mapped_len)).transpose()?;
    let prepared_covers_output = prepared_map.as_ref().is_some_and(|map| map.len() >= mapped_len);

    // As with speculative reservation, tmpfs fallocate would zero the whole
    // image serially before the output workers can fault their own pages.
    // An image mostly made of alignment padding (a section aligned to
    // 2 GiB) stays sparse, as lld leaves it: allocating or prefaulting it
    // would write gigabytes of zeros.
    let sparse =
        sparse_output || (total_size.saturating_sub(section_bytes) >= SPARSE_PADDING && total_size / 2 > section_bytes);
    #[cfg(target_os = "linux")]
    let allocate =
        !sparse && bald_output_policy::output::PRODUCTION.late_fallocate(reused, prepared_covers_output, total_size);
    #[cfg(target_os = "linux")]
    let tmpfs = allocate && !bald_output_prepopulate::prepopulate_supported_on_file_system(file);
    #[cfg(target_os = "linux")]
    if allocate && !tmpfs {
        let allocation_len = libc::off_t::try_from(tail.map_or(total_size, bald_output_split_map::Tail::at))
            .context("output file exceeds the platform file-offset limit")?;
        check_reservation(fallocate(file, FallocateFlags::empty(), 0, allocation_len))?;
    }

    let prepared = match prepared_map {
        Some(map) if !prepared_covers_output => grow_prepared_mapping(map, file, mapped_len)?,
        prepared => prepared,
    };
    let mut map = match prepared {
        Some(map) => map,
        // SAFETY: the link owns this output, and any prepared mapping is gone.
        None => {
            unsafe { MmapMut::map_mut(file) }.with_context(|| format!("cannot mmap output file {}", path.display()))?
        }
    };
    if map.len() < mapped_len {
        return Err(bald_error::internal("internal error: output mapping is shorter than the requested output size"));
    }
    if let Some(tail) = tail {
        tail.overlay(&mut map, mapped_len)?;
    }
    #[cfg(target_os = "linux")]
    if streaming_write {
        let _ = map.advise(Advice::HugePage);
        let _ = map.advise(Advice::Random);
    } else if !reused && bald_large_folio_output::large_folios(file) {
        // Workers then fault fresh output pages in large folios (see the crate);
        // reused outputs were not measured.
        let _ = map.advise(Advice::HugePage);
    }

    let populate = !bald_execution::embedded()
        && POPULATE_AVAILABLE
        && !sparse
        && bald_output_policy::output::PRODUCTION.populate_output(total_size, streaming_write);
    // Where the writers take the first fault themselves, don't start a
    // second pass over the fresh mapping with MADV_POPULATE_WRITE.
    #[cfg(target_os = "linux")]
    let populate = populate && !(tmpfs && total_size >= 128 << 20 && bald_output_prepopulate::writers_fault_tmpfs());
    let plan = if !populate {
        None
    } else if compare_reused {
        // Little-endian comparisons retain readable pages without dirtying
        // the symbol/string tail. Big-endian tables still need the byte swap.
        arch.big_endian().then_some(Plan::Tail(content_len))
    } else {
        // Fault only stored pages of a fresh image, or the whole file
        // for a reused one or when no stored ranges were supplied.
        let stored: Vec<_> = if reused || stored.is_empty() {
            vec![(0, mapped_len)]
        } else {
            stored
                .iter()
                .map(|&(start, end)| ((start as usize) & !4095, (end as usize).min(mapped_len)))
                .filter(|&(start, end)| start < end)
                .collect()
        };
        if small_device_image(arch, total_size) || mapped_len <= 64 << 20 && single_worker_cpu() {
            // Batch faults on small images where starting a helper costs more.
            #[cfg(target_os = "linux")]
            for &(start, end) in &stored {
                let _ = map.advise_range(Advice::PopulateWrite, start, end - start);
            }
            None
        } else {
            // Avoid dirtying gaps left for future incremental patches.
            let rooms = upfront_ranges.iter().flatten().copied().filter(|&(start, end)| end - start >= ROOM).collect();
            Some(Plan::Stored { content_end: content_len, stored, rooms })
        }
    };
    let mut map = PopulatingMap::new(map, mapped_len, plan);
    if reused {
        const ZERO_CHUNK: usize = 2 << 20;
        let ranges =
            upfront_ranges.internal_context("internal error: reused output is missing its validated clear ranges")?;
        // The ranges ascend without overlap, so each chunk splits off the front.
        let (mut rest, mut at) = (map.bytes_mut(), 0);
        let pieces: Vec<&mut [u8]> = ranges
            .into_iter()
            .flat_map(|(start, end)| stored_parts(file, start, end))
            .flat_map(|(start, end)| {
                (start..end).step_by(ZERO_CHUNK).map(move |offset| (offset, offset.saturating_add(ZERO_CHUNK).min(end)))
            })
            .map(|(start, end)| {
                let (piece, tail) = std::mem::take(&mut rest)[start - at..].split_at_mut(end - start);
                (rest, at) = (tail, end);
                piece
            })
            .collect();
        par.into_iter(pieces).for_each(|bytes| {
            // A page that is zero already is not stored to: a room cleared
            // by an earlier link stays clean, and is not written out again.
            for page in bytes.chunks_mut(ZERO_PAGE.len()) {
                if *page != ZERO_PAGE[..page.len()] {
                    page.fill(0);
                }
            }
        });
        for (start, end) in code_ranges.into_iter().flatten() {
            bald_elf_code_fill::code_fill_for(arch, lld, &mut map.bytes_mut()[start..end], start as u64);
        }
    }

    Ok(MappedOutput { map, prepared_covers_output })
}

/// The least gap between sections taken for room left to grow into.
const ROOM: usize = 8 << 20;
static ZERO_PAGE: [u8; 4096] = [0; 4096];

/// The parts of `start..end` still to clear by writing. A large gap (an
/// `--incremental` link's room after a debug section) is a hole wherever
/// nothing was stored since the link that made it, and a hole reads as the
/// zeros wanted: only what the file holds there is cleared. Punching the
/// rest out instead flushes and unmaps every prepared page of it, serially.
fn stored_parts(file: &std::fs::File, start: usize, end: usize) -> Vec<(usize, usize)> {
    if end - start < ROOM {
        return vec![(start, end)];
    }
    bald_output_populate::stored_extents(file, start, end).unwrap_or_else(|| vec![(start, end)])
}

/// `map` enlarged to `len` in place, or `None`, unmapped, if the output needs a new mapping.
fn grow_prepared_mapping(map: MmapMut, file: &std::fs::File, len: usize) -> Result<Option<MmapMut>> {
    #[cfg(target_os = "linux")]
    {
        let mut map = map;
        // The preparation worker has joined and no views of this mapping
        // have escaped. The file must cover the enlarged mapping first.
        if file.metadata()?.len() >= len as u64
            && unsafe { map.remap(len, memmap2::RemapOptions::new().may_move(true)) }.is_ok()
        {
            return Ok(Some(map));
        }
        drop(map);
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (file, len);
        drop(map);
    }
    Ok(None)
}

fn validate_upfront_ranges(ranges: &[(u64, u64)], output_len: usize) -> Result<Vec<(usize, usize)>> {
    let mut checked = Vec::with_capacity(ranges.len());
    let mut previous_end = 0usize;
    for &(start, end) in ranges {
        let start = usize::try_from(start).map_err(|e| int_context(e, "output clear range exceeds address space"))?;
        let end = usize::try_from(end).map_err(|e| int_context(e, "output clear range exceeds address space"))?;
        if start < previous_end || end < start || end > output_len {
            return Err(bald_error::internal("internal error: output clear ranges overlap or exceed the output image"));
        }
        checked.push((start, end));
        previous_end = end;
    }
    Ok(checked)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn unsupported_reservations_are_optional_but_capacity_errors_survive() {
        check_reservation(Ok(())).unwrap();
        check_reservation(Err(Errno::EOPNOTSUPP)).unwrap();
        for errno in [Errno::ENOSPC, Errno::EDQUOT, Errno::EFBIG] {
            let error = check_reservation(Err(errno)).unwrap_err();
            assert_eq!(error.downcast_ref::<std::io::Error>().unwrap().raw_os_error(), Some(errno as i32));
        }
    }

    #[test]
    fn chunked_gap_planning_matches_one_pass() {
        // Jobs with gaps of 0..3 bytes, a nested range over some gaps, and
        // incremental slots for code: chunks seeded from the job before
        // them must plan what one pass does.
        let mut at = 100usize;
        let jobs: Vec<Job> = (0..GAP_CHUNK * 3 + 17)
            .map(|i| {
                at += i % 4;
                let len = 1 + i % 5;
                let output = bald_output_apply_types::OutputRange::within(at, len, usize::MAX).unwrap();
                at += len;
                Job { section: bald_input_types::InputSectionId::from_u32(0, i as u32), output, addr: 0 }
            })
            .collect();
        for (slotted, nested) in
            [(false, vec![(1000, 1003), (20_000, 20_009)]), (true, Vec::new()), (true, vec![(1000, 1003)])]
        {
            let nested = NestedRanges::new(nested).unwrap();
            let start = GapState { previous_end: 90, slot_end: None };
            let mut one = vec![JobGap::new(0); jobs.len()];
            let mut one_pieces = Vec::new();
            let one_end = plan_gaps(&jobs, &mut one, start, (slotted, &nested), &mut one_pieces).unwrap();
            let mut chunked = vec![JobGap::new(0); jobs.len()];
            let mut chunked_pieces = Vec::new();
            let mut end = start;
            for (index, (jobs_here, gaps)) in jobs.chunks(GAP_CHUNK).zip(chunked.chunks_mut(GAP_CHUNK)).enumerate() {
                let state = if index == 0 { start } else { GapState::after(&jobs[index * GAP_CHUNK - 1], slotted) };
                end = plan_gaps(jobs_here, gaps, state, (slotted, &nested), &mut chunked_pieces).unwrap();
            }
            assert!(one.iter().zip(&chunked).all(|(a, b)| (a.leading(), a.trailing()) == (b.leading(), b.trailing())));
            assert_eq!(one_pieces, chunked_pieces);
            assert_eq!((one_end.previous_end, one_end.slot_end), (end.previous_end, end.slot_end));
        }
    }

    fn reused_file(file: &tempfile::NamedTempFile, size: u64) -> MapRequest<'_> {
        MapRequest {
            compare_reused: false,
            path: file.path(),
            file: file.as_file(),
            prepared_map: None,
            total_size: size,
            symtab_off: size,
            section_bytes: size,
            sparse_output: false,
            reused: true,
            streaming_write: false,
            upfront: &[],
            upfront_code: (&[], bald_elf_types::Arch::X86_64, false),
            stored: &[],
            tail: None,
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn one_cpu_worker_prepares_output_without_a_helper() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            let _restore = bald_test_support_par::affinity::pin_one();
            assert!(single_worker_cpu());
            let file = tempfile::NamedTempFile::new().unwrap();
            let bytes = vec![91; 1 << 20];
            std::fs::write(file.path(), &bytes).unwrap();
            let MappedOutput { mut map, .. } =
                bald_test_support_par::par(|par| map_output(par, reused_file(&file, bytes.len() as u64))).unwrap();
            assert!(!map.has_worker());
            assert_eq!(map.bytes_mut(), bytes);
            map.bytes_mut()[8191] = 42;
            map.finish().unwrap();
            assert_eq!(std::fs::read(file.path()).unwrap()[8191], 42);
        });
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn fresh_tmpfs_on_a_busy_pool_faults_only_what_the_writers_store() {
        let Ok(dir) = tempfile::tempdir_in("/dev/shm") else { return };
        let parent = std::fs::File::open(dir.path()).unwrap();
        if bald_output_prepopulate::prepopulate_supported_on_file_system(&parent) {
            return;
        }
        let workers = std::thread::available_parallelism().unwrap().get().min(16);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            if !bald_output_prepopulate::writers_fault_tmpfs() {
                return;
            }
            const SIZE: u64 = 128 << 20;
            let tx = OutputTransaction::default();
            let span = (SIZE as usize, SIZE as usize);
            let path = dir.path().join("out");
            let early = LayoutPrepopulate::start(tx.staging(), &path, span, 2, true, false).unwrap();
            assert!(early.is_none());
            assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);

            let file = tempfile::NamedTempFile::new_in(dir.path()).unwrap();
            file.as_file().set_len(SIZE).unwrap();
            let request = MapRequest { reused: false, ..reused_file(&file, SIZE) };
            let MappedOutput { mut map, .. } = map_output(par, request).unwrap();
            assert!(!map.has_worker());
            let bytes = map.bytes_mut();
            bytes[0] = 23;
            bytes[SIZE as usize - 1] = 42;
            let map = map.finish().unwrap();
            assert_eq!((map[0], map[4096], map[map.len() - 1]), (23, 0, 42));
        });
    }

    fn grow_prepared(extend_file: bool) -> Result<()> {
        let file = tempfile::NamedTempFile::new().unwrap();
        file.as_file().set_len(8192).unwrap();
        // SAFETY: the test owns this fresh file exclusively and only extends it
        // while mapped. The old mapping is consumed by map_output.
        let mut map = unsafe { MmapMut::map_mut(file.as_file()) }.unwrap();
        map[8191] = 42;
        if extend_file {
            file.as_file().set_len(32768).unwrap();
        }
        let request =
            MapRequest { prepared_map: Some(map), reused: false, streaming_write: true, ..reused_file(&file, 32768) };
        let MappedOutput { mut map, .. } = bald_test_support_par::par(|par| map_output(par, request))?;
        assert_eq!(map.bytes_mut()[8191], 42);
        map.bytes_mut()[32767] = 17;
        map.finish().unwrap();
        let bytes = std::fs::read(file.path()).unwrap();
        assert_eq!((bytes[8191], bytes[32767]), (42, 17));
        Ok(())
    }

    #[test]
    fn prepared_mapping_grows_without_losing_content() {
        grow_prepared(true).unwrap();
    }

    #[test]
    fn growth_rejects_a_file_shorter_than_the_requested_mapping() {
        assert!(grow_prepared(false).is_err());
    }

    #[test]
    #[cfg(unix)]
    fn reused_output_clears_what_a_sparse_gap_holds() {
        use std::os::unix::fs::FileExt as _;
        let file = tempfile::NamedTempFile::new().unwrap();
        let len = 40usize << 20;
        file.as_file().set_len(len as u64).unwrap();
        // Written through the descriptor, and through a mapping still dirty.
        file.as_file().write_all_at(&[7; 5000], 3 << 20).unwrap();
        file.as_file().write_all_at(&[8; 3], (30 << 20) - 1).unwrap();
        let mut old = unsafe { MmapMut::map_mut(file.as_file()) }.unwrap();
        old[(17 << 20) + 5..(17 << 20) + 9000].fill(9);
        old[..100].fill(1);
        old[len - 100..].fill(2);
        let mut expected = vec![0; len];
        expected[..100].fill(1);
        expected[len - 100..].fill(2);
        expected[30 << 20..(30 << 20) + 2].fill(8);
        let range = (100usize, 30usize << 20);
        let request = MapRequest { upfront: &[(range.0 as u64, range.1 as u64)], ..reused_file(&file, len as u64) };
        let MappedOutput { map, .. } = bald_test_support_par::par(|par| map_output(par, request)).unwrap();
        let map = map.finish().unwrap();
        assert!(*map == *expected);
        drop((map, old));
        assert!(std::fs::read(file.path()).unwrap() == expected);
    }
}
