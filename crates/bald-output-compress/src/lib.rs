//! `--compress-debug-sections` and `--compress-sections`: each compressed
//! output section's bytes, assembled as the write would and compressed.
use anyhow::{Context, Result, bail};
use bald_address_domains::FileOffset;
use bald_elf_abi::Chdr;
use bald_elf_types::{ELFCOMPRESS_ZLIB, ELFCOMPRESS_ZSTD, SHF_ALLOC, SHF_COMPRESSED};
use bald_error::InternalErrorExt as _;
use bald_input_cache_state as cache;
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_output_apply::apply_relocations;
use bald_output_apply_types::{Job, RelocationLayout};
use bald_output_build::{DebugBlob, JobLayout, build_jobs};
use bald_output_bytes::copy_bytes;
use bald_par::{Par, ParIteratorExt};
use bald_resolve_types::Resolution;
use rayon::prelude::*;
#[derive(Clone, Copy)]
pub struct CompressionLayout<'a, 'link> {
    pub jobs: JobLayout<'a, 'link>,
    pub relocation: RelocationLayout<'a, 'link>,
    pub merge: &'a bald_layout_placement::merge::MergeRows<'link>,
    /// Every script data and fill write, in either personality.
    pub script_writes: &'a [bald_layout_script_types::ScriptWrite],
}
/// Compress non-allocated output sections into ELF `SHF_COMPRESSED` blobs.
/// Runs after `compute` and before `write`; the caller commits the resulting
/// section geometry with [`apply_compressed_sections`].
///
/// Each candidate's fully relocated bytes are assembled as the write phase
/// would produce them (the same copy + `apply_relocations`, and the owned
/// fragments of a merged section), compressed, and kept only when smaller.
/// The sections are non-allocated, so this moves no address and no relocated
/// byte; only the file offsets of the non-allocated tail change. On any
/// assembly error a section is left raw: compression is an opt-in size
/// optimization, never a correctness dependency.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn compress_sections<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: CompressionLayout<'_, 'link>,
    debug: bald_args_elf::DebugCompress,
    rules: &[(bald_symbol_pattern::Pattern, bald_args_elf::DebugCompress)],
    cache: (cache::CacheRecorder<'_>, bool, bool),
) -> Result<Vec<DebugBlob>> {
    compress_sections_with_sources(par, storage, files, resolution, layout, debug, rules, cache, &|_, _, _| {})
}

type RetainSource<'a> = dyn Fn(OutputSectionId, &[u8], Vec<u8>) + Sync + 'a;

/// Offer the relocated bytes to the caller for direct use during indexing.
/// Only independently encoded streams qualify. Never reuse an input in
/// place of validating or decompressing a persistent cache record.
#[expect(clippy::too_many_arguments, reason = "compression inputs and the relocated section consumer")]
pub fn compress_sections_with_sources<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: CompressionLayout<'_, 'link>,
    debug: bald_args_elf::DebugCompress,
    rules: &[(bald_symbol_pattern::Pattern, bald_args_elf::DebugCompress)],
    cache: (cache::CacheRecorder<'_>, bool, bool),
    retain: &RetainSource<'_>,
) -> Result<Vec<DebugBlob>> {
    let layout = CompressionLayout { relocation: layout.relocation.with_files(files), ..layout };
    let compression = bald_debug_compress::reuse::Cache::new(
        cache.0.read(),
        cache.1,
        bald_relink_reuse::ReuseStore::ElfCompression,
        cache.2,
    );
    // What to do with one output section: `--compress-debug-sections` speaks
    // for `.debug*`, and a later `--compress-sections` rule overrides it —
    // including with `none`, which is how a build compresses everything but
    // one section.
    let scheme_of = |name: &[u8]| {
        let mut scheme = if name.starts_with(b".debug") { debug } else { bald_args_elf::DebugCompress::None };
        for (pat, s) in rules {
            if pat.matches(name) {
                scheme = *s;
            }
        }
        scheme
    };
    if layout.relocation.lld && !rules.is_empty() {
        for section in layout.relocation.outsecs {
            if section.flags & SHF_ALLOC != 0
                && rules
                    .iter()
                    .rev()
                    .find(|(pattern, _)| pattern.matches(&section.name))
                    .is_some_and(|(_, scheme)| *scheme != bald_args_elf::DebugCompress::None)
            {
                bail!(
                    "--compress-sections: section '{}' with the SHF_ALLOC flag cannot be compressed",
                    String::from_utf8_lossy(&section.name)
                );
            }
        }
    }
    // Phase 1: assemble each candidate's relocated content and compress it,
    // sections in parallel and each section's shards in parallel inside
    // `bald_debug_compress`. Purely an immutable read of `layout`.
    let candidates: Vec<usize> = (layout.relocation.outsecs.iter().enumerate())
        .filter(|(_, osec)| {
            // Allocated sections are out: a loader reads them as they are,
            // and compressing one would be a section the program cannot use.
            osec.flags & SHF_ALLOC == 0
                && !osec.is_nobits()
                && scheme_of(&osec.name) != bald_args_elf::DebugCompress::None
        })
        .map(|(idx, _)| idx)
        .collect();
    // A script's data and fill bytes are written at uncompressed offsets:
    // such a section stays raw rather than lose them or overwrite its
    // neighbours.
    let scripted: std::collections::HashSet<OutputSectionId> = (layout.script_writes.iter())
        .filter(|write| write.len != 0 && !write.pattern.is_empty())
        .map(|write| write.out_sec)
        .collect();
    let candidates: Vec<usize> = candidates
        .into_iter()
        .filter(|&index| !scripted.contains(&OutputSectionId::from_usize_unchecked(index)))
        .collect();
    let mut wanted = vec![false; layout.relocation.outsecs.len()];
    for &index in &candidates {
        wanted[index] = true;
    }
    let Ok((all_jobs, spans)) = build_jobs::<false>(
        par,
        storage,
        cache::CacheRecorder::disabled(),
        files,
        JobLayout { only: Some(&wanted), ..layout.jobs },
        false,
    ) else {
        return Ok(Vec::new());
    };
    if !all_jobs.is_empty() {
        layout.relocation.prepare_twins(par);
    }
    // Index the spans by output section so each candidate can find its jobs.
    let mut span_of: Vec<(usize, usize)> = vec![(0, 0); layout.relocation.outsecs.len()];
    for &span in &spans {
        let range = span.range();
        span_of[span.output_section.index()] = (range.start, range.end);
    }
    // Output sections that receive SHF_MERGE fragments (`.debug_str`,
    // `.debug_line_str`, `.comment`): these have no copy jobs, so they need
    // the merge path below to assemble their bytes.
    let merge_targets: std::collections::HashSet<OutputSectionId> = layout.merge.iter().map(|fm| fm.outsec).collect();
    // Even a candidate left raw can become compressible after an edit.
    // Record its current contributors while the uncompressed jobs still exist.
    if cache.0.read().is_enabled() && !candidates.is_empty() {
        let mut opaque = vec![Vec::new(); files.len()];
        for &index in &candidates {
            let (start, end) = span_of[index];
            for job in &all_jobs[start..end] {
                opaque[job.section.file().index()].push(job.section.section());
            }
        }
        for (object, mut sections) in files.iter().zip(opaque) {
            if !sections.is_empty() {
                sections.sort_unstable();
                cache.0.record_opaque(object.cache_record, sections);
            }
        }
    }
    let blobs: Vec<Option<DebugBlob>> = par
        .iter(&candidates)
        .map_par(|par, &idx| {
            let osec = &layout.relocation.outsecs[idx];
            let scheme = scheme_of(&osec.name);
            let ch_type =
                if scheme == bald_args_elf::DebugCompress::Zstd { ELFCOMPRESS_ZSTD } else { ELFCOMPRESS_ZLIB };
            let (job_start, job_end) = span_of[idx];
            let jobs = all_jobs.get(job_start..job_end)?;
            let output_section = OutputSectionId::from_usize_unchecked(idx);
            let is_merge = merge_targets.contains(&output_section);
            if jobs.is_empty() && !is_merge {
                return None; // no content
            }
            let scratch = assemble(par, files, resolution, layout, osec, output_section, jobs, is_merge)?;
            // Fixed shard boundaries and a fixed level keep the stream, and so
            // the whole link, byte-identical across runs and thread counts.
            let mut parts = if scheme == bald_args_elf::DebugCompress::Zstd {
                if osec.name.starts_with(b".debug") {
                    compression.zstd_debug_parts(par, &scratch)
                } else {
                    compression.zstd_parts(par, &scratch)
                }
            } else {
                compression.zlib_parts(par, &scratch, bald_debug_compress::ZLIB_LEVEL)
            };
            let chdr = Chdr {
                ch_type,
                ch_reserved: 0,
                ch_size: osec.size,       // uncompressed length
                ch_addralign: osec.align, // ORIGINAL alignment
            };
            let arch = layout.relocation.arch;
            let mut header = Vec::with_capacity(24);
            if arch.is_32bit() {
                // Elf32_Chdr: type, size and alignment words, no padding.
                for word in [ch_type, osec.size as u32, osec.align as u32] {
                    header.extend_from_slice(&word.to_le_bytes());
                }
            } else {
                header.extend_from_slice(bytemuck::bytes_of(&chdr));
            }
            if arch.big_endian() {
                let class = bald_elf_byteorder::Class::of(arch.is_32bit());
                bald_elf_byteorder::swap_records(par, &mut header, class.chdr);
            }
            parts.insert(0, header);
            let blob = DebugBlob { section: output_section, parts };
            // GNU ld's rule: keep it only if it shrank. A section that would
            // grow stays raw (no flag), so its normal copy jobs still run in
            // `write`.
            if blob.size() >= osec.size {
                return None;
            }
            if !cache.2 && blob.parts.len() > 2 && osec.size <= 1 << 32 {
                retain(output_section, &osec.name, scratch);
            }
            Some(blob)
        })
        .collect();
    let blobs: Vec<DebugBlob> = blobs.into_iter().flatten().collect();
    Ok(blobs)
}
/// The bytes `write` would produce for `osec`: its copy jobs, relocated, and
/// for a merged section (`.debug_str`) each fragment's owning occurrence.
/// `None` when any piece cannot be assembled.
#[expect(clippy::too_many_arguments, reason = "a section's pieces and the Par that relocates them")]
fn assemble<'link>(
    par: &Par,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: CompressionLayout<'_, 'link>,
    osec: &OutputSection,
    output_section: OutputSectionId,
    jobs: &[Job],
    is_merge: bool,
) -> Option<Vec<u8>> {
    let scratch_len = usize::try_from(osec.size).ok()?;
    let mut scratch = Vec::new();
    scratch.try_reserve_exact(scratch_len).ok()?;
    scratch.resize(scratch_len, 0);
    let output_offset = usize::try_from(osec.offset).ok()?;
    // Validate every job before applying any relocations. Only ordered,
    // disjoint jobs can take their destinations from a shrinking suffix.
    let output_end = output_offset.checked_add(scratch_len)?;
    let mut previous_end = output_offset;
    let mut apart = true;
    for job in jobs {
        if job.output.start() < output_offset || job.output.end() > output_end {
            return None;
        }
        apart &= previous_end <= job.output.start();
        previous_end = job.output.end();
    }
    let copy = |par: &Par, job: &Job, dst: &mut [u8]| -> Option<()> {
        let obj = files.get(job.section.file().index())?;
        let src = obj.section_bytes(job.section.section().index()).ok()?;
        let relaxed = layout.relocation.deletions.relaxed(job.section, src);
        if dst.len() != relaxed.len() {
            return None;
        }
        copy_bytes(dst, &relaxed);
        apply_relocations(par, job, dst, obj, resolution, &layout.relocation, src).ok()
    };
    if apart && jobs.len() > 1 && scratch_len >= 256 << 10 {
        let mut rest = scratch.as_mut_slice();
        let mut base = output_offset;
        let mut destinations = Vec::with_capacity(jobs.len());
        for job in jobs {
            rest.split_off_mut(..job.output.start() - base)?;
            destinations.push(rest.split_off_mut(..job.output.len())?);
            base = job.output.end();
        }
        par.iter(jobs)
            .zip(par.into_iter(destinations))
            .with_max_len(1)
            .try_for_each_par(|par, (job, dst)| copy(par, job, dst).ok_or(()))
            .ok()?;
    } else {
        for job in jobs {
            let place = job.output.start() - output_offset..job.output.end() - output_offset;
            copy(par, job, scratch.get_mut(place)?)?;
        }
    }
    if !is_merge {
        return Some(scratch);
    }
    // A giant link's fragment tables are expanded on first use, which takes
    // far longer than the copies: expand them on the pool.
    let rows: Vec<_> = layout
        .merge
        .par_rows(par)
        .with_max_len(1)
        .filter(|(_, map)| map.outsec == output_section && map.owns_fragments())
        .map(|(&section, map)| (section, map.fragments()))
        .collect();
    // Merge strings carry no relocations.
    for (section, fragments) in rows {
        let object = files.get(section.file().index())?;
        let data = object.section_bytes(section.section().index()).ok()?;
        for f in fragments.iter().filter(|f| f.owned) {
            let destination_start = usize::try_from(f.out_off).ok()?;
            let input_start = usize::try_from(f.in_off).ok()?;
            let len = usize::try_from(f.len).ok()?;
            let source = data.get(input_start..input_start.checked_add(len)?)?;
            scratch.get_mut(destination_start..destination_start.checked_add(len)?)?.copy_from_slice(source);
        }
    }
    Some(scratch)
}
pub fn apply_compressed_sections(
    blobs: &[DebugBlob],
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
    file_data_end: &mut u64,
    alignment: CompressedAlignment,
) -> Result<()> {
    if blobs.is_empty() {
        return Ok(());
    }
    // Phase 2: rewrite the compressed sections' geometry.
    for blob in blobs {
        let osec = outsecs
            .get_mut(blob.section.index())
            .internal_context("internal error: compressed blob references missing output section")?;
        osec.flags |= SHF_COMPRESSED;
        osec.align = alignment.0;
        osec.size = blob.size();
    }
    // Phase 3: re-flow the non-alloc file-offset suffix, mirroring the layout
    // pass. The first non-alloc section's offset is unchanged (nothing before
    // it shrank), so anchor the cursor there and re-place the rest.
    let mut cursor: Option<u64> = None;
    for &i in order {
        let osec = &mut outsecs[i];
        if osec.flags & SHF_ALLOC != 0 {
            continue;
        }
        if osec.is_nobits() {
            if let Some(c) = cursor {
                osec.offset = FileOffset::new(c);
            }
            continue;
        }
        let c = cursor.unwrap_or(osec.offset.get());
        let align = osec.align.max(1);
        if !align.is_power_of_two() {
            return Err(bald_error::internal("internal error: output-section alignment is not a power of two"));
        }
        let o = bald_arithmetic::checked_align_up_pow2(c, align)
            .context("compressed output-section alignment overflows")?;
        osec.offset = FileOffset::new(o);
        cursor = Some(o.checked_add(osec.size).context("compressed output-section range overflows")?);
    }
    if let Some(c) = cursor {
        *file_data_end = c;
    }
    Ok(())
}
/// The alignment available for a compressed section in this output format.
#[derive(Clone, Copy)]
pub struct CompressedAlignment(u64);

/// GNU aligns compressed sections for their ELF compression header. LLD uses one.
pub fn compressed_alignment(lld: bool, arch: bald_elf_types::Arch) -> CompressedAlignment {
    CompressedAlignment(if lld { 1 } else { bald_layout_placement::elf_class(arch).word_size() })
}
