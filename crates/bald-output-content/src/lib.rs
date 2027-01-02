mod copy;
use anyhow::Result;
use bald_input_types::FileRef;
use bald_layout_merge_types::{MergeWritePlan, OutputSectionId};
use bald_layout_types::{Layout, MetadataSection};
use bald_output_apply::refused::{report, report_survived};
use bald_output_apply_types::{Job, JobGap, JobSpan, RelocationLayout, Survived, UnappliedPlaces};
use bald_output_build::DebugBlob;
use bald_output_content_gate::{ChunkGate, EarlyDigest};
use bald_output_content_tables::{digest, got, merge};
use bald_output_notes::{NoteLayout, SectionValue};
use bald_output_synthetic::{IpltLayout, VeneerLayout, write as write_synthetic};
use bald_par::Par;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;
use bald_undefined_references::refused::Reporter;
pub struct ContentRequest<'a, 'link> {
    pub copy: CopyRequest<'a, 'link>,
    pub debug_blobs: &'a [DebugBlob],
}

pub struct CopyRequest<'a, 'link> {
    pub inputs: CopyInputs<'a, 'link>,
    pub plan: CopyPlan<'a>,
    pub mode: CopyMode,
    pub early_digest: Option<EarlyDigest<'a>>,
}

pub struct CopyInputs<'a, 'link> {
    pub record_a53: bool,
    /// Each `.text` section sits in an `--incremental` slot.
    pub slots: bool,
    pub reuse: Option<&'a bald_elf_reuse::Reuse>,
    pub cache: bald_input_cache_state::CacheRecorder<'link>,
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub layout: ContentLayout<'a, 'link>,
}

#[derive(Clone, Copy)]
pub struct ContentLayout<'a, 'link> {
    relocation: RelocationLayout<'a, 'link>,
    merge: &'a bald_layout_placement::merge::MergeRows<'link>,
    merge_writes: &'a MergeWritePlan<'a>,
    image: &'a bald_layout_types::ImageLayout,
    stubs: VeneerLayout<'a>,
    got_sec: Option<OutputSectionId>,
    iplt: Option<IpltLayout<'a>>,
    notes: NoteLayout<'a>,
    sframe: Option<&'a MetadataSection<bald_sframe::Plan>>,
    script_writes: &'a [bald_layout_script_types::ScriptWrite],
    linker_contents: &'a [(OutputSectionId, u64, u64)],
    placement_candidates: &'a [Option<&'link [u32]>],
    diagnostics: Option<&'a bald_args_diagnostics::Diagnostics>,
}

fn note<'a, T, U>(metadata: Option<&'a MetadataSection<T>>, value: impl FnOnce(&'a T) -> U) -> Option<SectionValue<U>> {
    metadata.map(|note| SectionValue::new(note.section, value(&note.value)))
}

impl<'a, 'link> ContentLayout<'a, 'link> {
    /// How to report errors. `recover` goes on after them, for `--noinhibit-exec`,
    /// and holds whether text relocations are refused.
    pub fn with_error_reports(
        mut self,
        (diagnostics, recover): (&'a bald_args_diagnostics::Diagnostics, Option<bool>),
    ) -> Self {
        self.diagnostics = Some(diagnostics);
        self.relocation.report_errors = recover.map(|_| diagnostics);
        self.relocation.suppress_textrel = recover == Some(true);
        self
    }
    pub fn from_layout(layout: &'a Layout<'link>, files: &'a [FileRef<'link>], apply_dynamic_relocs: bool) -> Self {
        let mut relocation = RelocationLayout::from_layout(layout, files);
        relocation.unapplied = UnappliedPlaces::of(layout)
            .filter(|places| {
                !apply_dynamic_relocs
                    || (relocation.lld || layout.target.arch.is_x86_64())
                        && layout.target.arch.uses_rela()
                        && (!places.glob_dat.is_empty() || places.abs64_sites.iter().any(|sites| !sites.is_empty()))
            })
            .map(|mut places| {
                places.apply_relative = apply_dynamic_relocs;
                places
            });
        let metadata = &layout.metadata;
        Self {
            relocation,
            merge: &layout.sections.merge,
            merge_writes: &layout.sections.merge_writes,
            image: &layout.image,
            linker_contents: &layout.sections.linker_contents,
            placement_candidates: &layout.sections.placement_candidates,
            stubs: VeneerLayout::of(layout),
            got_sec: layout.synthetic.got_sec,
            iplt: layout.synthetic.ifunc_sections.map(|sections| IpltLayout {
                arm_thumb: layout.metadata.arm_thumb(layout.target.arch),
                ppc64_power10_stubs: layout.target.ppc64_power10_stubs,
                arch: layout.target.arch,
                outsecs: &layout.sections.outsecs,
                sections,
                resolvers: &layout.synthetic.iplt_resolvers,
                table: &layout.synthetic.iplt,
                pic: layout.image.pie || layout.dynamic.shared,
                got_base: if layout.target.arch.is_ppc64() {
                    layout.synthetic.ppc64_toc.wrapping_sub(0x8000)
                } else {
                    layout.synthetic.got_base
                },
                ibt: layout.metadata.landing_pads || sections.ibt,
                unapplied: !apply_dynamic_relocs && (sections.rela_iplt.is_some() || layout.dynamic.info.is_some()),
            }),
            notes: NoteLayout {
                lld: layout.target.lld,
                arch: layout.target.arch,
                outsecs: &layout.sections.outsecs,
                gnu_property: note(metadata.gnu_property.as_ref(), Vec::as_slice),
                riscv_attributes: note(metadata.riscv_attributes.as_ref(), Vec::as_slice),
                package: note(metadata.package.as_ref(), Vec::as_slice),
                memtag: note(metadata.memtag.as_ref(), |value| *value),
                build_id: note(metadata.build_id.as_ref(), |value| value.len()),
            },
            sframe: metadata.sframe.as_ref(),
            script_writes: &layout.script.script_writes,
            diagnostics: None,
        }
    }

    fn code_fill(self) -> bald_output_code_fill::CodeFillLayout<'a, 'link> {
        bald_output_code_fill::CodeFillLayout {
            arch: self.relocation.arch,
            lld: self.relocation.lld,
            outsecs: self.relocation.outsecs,
            placements: self.relocation.placements,
            placement_candidates: self.placement_candidates,
            icf_folded: self.relocation.icf_folded,
            merge: self.relocation.merge,
            deletions: self.relocation.deletions,
            stubs: self.stubs,
            image: self.image,
            linker_contents: self.linker_contents,
            script_writes: self.script_writes,
        }
    }
}

fn early_chunks(copy: &CopyRequest<'_, '_>) -> Option<digest::EarlyChunks> {
    let digest = copy.early_digest?;
    let layout = copy.inputs.layout;
    let outsecs = layout.relocation.outsecs;
    let range = |id: OutputSectionId, from: u64, to: u64| {
        let offset = outsecs[id].offset;
        ((offset + from).get(), (offset + to).get())
    };
    let groups = layout.merge_writes.groups();
    // Without a retained plan, discover merged strings after copying.
    let discovered = groups.is_empty().then_some(layout.relocation.merge);
    let script = layout.script_writes.iter();
    Some(digest::EarlyChunks::plan(
        digest.boundary_chunk,
        digest::ChunkWriters {
            sections: &mut outsecs
                .iter()
                .filter(|section| !section.is_nobits())
                .map(|section| (section.offset.get(), (section.offset + section.size).get())),
            groups: &mut groups.iter().map(|group| {
                let (first, last) = group.first_and_last();
                let end = last.out_off + last.bytes().len() as u32;
                range(group.outsec, first.out_off.into(), end.into())
            }),
            copies: &mut copy.plan.spans.iter().map(|span| {
                let jobs = &copy.plan.jobs[span.range()];
                let (start, end) = (jobs[0].output.start(), jobs[jobs.len() - 1].output.end());
                (start as u64, end as u64)
            }),
            others: &mut script
                .map(|write| range(write.out_sec, write.offset, write.offset + write.len))
                .chain(
                    discovered
                        .into_iter()
                        .flatten()
                        .map(|fragments| range(fragments.outsec, 0, outsecs[fragments.outsec].size)),
                )
                .chain(layout.linker_contents.iter().map(|&(id, from, to)| range(id, from, to)))
                .chain(bald_output_code_fill::stub_spans(layout.stubs).map(|(at, end)| (at as u64, end as u64))),
        },
    ))
}

pub struct CopyPlan<'a> {
    pub jobs: &'a [Job],
    pub spans: &'a [JobSpan],
    /// Input coverage reported by [`bald_output_build::build_jobs_with_coverage`].
    pub covers_code: bool,
    pub job_gaps: &'a [JobGap],
    pub ordered_chunk_bytes: Option<usize>,
}

#[derive(Clone, Copy)]
pub struct CopyMode {
    pub compare_reused: bool,
    pub reused: bool,
    pub prepared_covers_output: bool,
    pub retained_merge_bytes: u64,
}

/// The copy's errors; `bald_output_compare::run`'s public signature
/// names the type.
type CopyError = bald_output_compare::JobErrors;

pub fn write_content(par: &Par, request: ContentRequest<'_, '_>, output: &mut ImageMut<'_>) -> Result<()> {
    let CopyInputs { files, resolution, layout, .. } = request.copy.inputs;
    let relocation = &layout.relocation;
    if relocation.report_errors.is_none() && relocation.arch != bald_elf_types::Arch::Sparc64 {
        return write(par, request, output);
    }
    let survived = Survived::default();
    let mut request: ContentRequest<'_, '_> = request;
    request.copy.inputs.layout.relocation.survived = Some(&survived);
    let result = write(par, request, output);
    let Some(diagnostics) = relocation.report_errors else {
        // The warnings of the target, as it prints them itself.
        let mut jobs = survived.into_inner();
        jobs.sort_by_key(|(job, _)| job.output.start());
        for message in jobs.iter().flat_map(|(_, messages)| messages) {
            eprintln!("bald: warning: {}", message.text);
        }
        return result;
    };
    let reporter = Reporter { diagnostics, lld: layout.relocation.lld, demangle: true };
    report_survived(par, reporter, files, resolution, &layout.relocation, survived)?;
    result
}

fn write(par: &Par, request: ContentRequest<'_, '_>, output: &mut ImageMut<'_>) -> Result<()> {
    let ContentRequest { copy, debug_blobs } = request;
    copy.inputs.layout.relocation.prepare_twins(par);
    let copy_error = CopyError::default();
    // Copy jobs refill reused gaps too. Relaxed fall-through padding must
    // run after those stores, rather than racing their default trap fill.
    let fill = copy.inputs.layout.code_fill();
    let pad_ordered = !copy.mode.reused
        && copy.plan.covers_code
        && copy.plan.ordered_chunk_bytes.is_some()
        && fill.can_pad_with_jobs(copy.plan.spans.iter().map(|s| s.output_section));
    let defer_fill = copy.mode.reused && fill.lld && fill.arch.is_x86_family() && !fill.deletions.is_empty();
    let chunks = if defer_fill { None } else { early_chunks(&copy) };
    // An ordered copy, or a reused output's copy, whose jobs also clear the
    // gaps between them, writes every byte of the chunks it owns.
    let gated = copy.plan.ordered_chunk_bytes.is_some() || (copy.mode.reused && !copy.mode.compare_reused);
    let gated_digest = copy.early_digest.zip(chunks.as_ref()).filter(|_| gated);
    let files = copy.inputs.files;
    let copy_pads = copy.mode.reused || pad_ordered;
    use bald_output_code_fill::Padding;
    let copy_run = if gated_digest.is_some() || copy_pads {
        // For gated chunks any padding outside the copy must finish
        // before registration. A padded copy registers its gaps too.
        if !defer_fill {
            bald_output_code_fill::write_code_fill(par, output, files, fill, copy_pads);
        }
        let view = output.shared();
        let gate = gated_digest.map(|(digest, chunks)| {
            let gate = ChunkGate::new(chunks, digest, fill.outsecs, view);
            gate.fill_done(par);
            gate
        });
        let padding = Padding::planned(pad_ordered);
        copy::run(par, &copy, chunks.as_ref(), gate.as_ref(), &copy_error, view, padding)?
    } else {
        let unplanned = copy.plan.ordered_chunk_bytes.is_none() && !copy.inputs.cache.is_enabled();
        bald_output_code_fill::copy_with_code_fill(par, output, files, fill, unplanned, |par, view, padding| {
            copy::run(par, &copy, chunks.as_ref(), None, &copy_error, view, padding)
        })?
    };
    // No parallel copy or fill is still running. Borrow the full output now,
    // and limit the merge writers' shared view to their own pass.
    let layout = &copy.inputs.layout;
    got::write(output, copy.inputs.resolution, &layout.relocation, layout.got_sec)?;
    if layout.merge_writes.is_empty() {
        merge::write_discovered(par, output.shared(), copy.inputs.files, layout.merge, layout.relocation.outsecs)?;
    } else if !copy_run.overlapped_merge() {
        copy::write_retained_merge(
            par,
            layout.merge_writes.groups(),
            layout.relocation.outsecs,
            output.shared(),
            copy.early_digest.zip(chunks.as_ref()),
            copy_run,
        );
    }
    // Every cached link records where its erratum fixes went (an in-place
    // patch needs them; Ubuntu's AArch64 GCC asks for them by default).
    let a53 = (copy.inputs.record_a53 && layout.relocation.arch.is_aarch64())
        .then(|| {
            copy.inputs.reuse.and_then(|_| {
                bald_elf_incr_errata::record::Capture::new(
                    output,
                    copy.inputs.files,
                    copy.inputs.cache,
                    (layout.relocation.placements, layout.relocation.outsecs, copy.inputs.slots),
                    layout.stubs.patches,
                )
            })
        })
        .flatten();
    write_synthetic(
        par,
        output,
        debug_blobs,
        layout.relocation.outsecs,
        layout.iplt,
        layout.stubs,
        layout.notes,
        layout.linker_contents,
    )?;
    if let Some(a53) = a53
        && let Some(reuse) = copy.inputs.reuse
    {
        let _ = a53.finish(output, &reuse.session);
    }
    if let Some(sframe) = layout.sframe {
        let outsecs = layout.relocation.outsecs;
        let section = &outsecs[sframe.section];
        let (files, values) = (copy.inputs.files, layout.relocation.values);
        bald_sframe::write(
            par,
            output,
            &sframe.value,
            section,
            outsecs,
            files,
            values,
            layout.relocation.symbol_flags,
        )?;
    }
    if defer_fill {
        bald_output_code_fill::write_code_fill(par, output, copy.inputs.files, fill, true);
    }
    let failed = copy_error.into_inner();
    if failed.is_empty() { Ok(()) } else { Err(refused(par, &copy.inputs, failed)) }
}

/// Every relocation that the copy refused, as one error.
#[cold]
fn refused(par: &Par, inputs: &CopyInputs<'_, '_>, failed: Vec<(Job, anyhow::Error)>) -> anyhow::Error {
    let unset = bald_args_diagnostics::Diagnostics::default();
    let layout = &inputs.layout;
    let diagnostics = layout.diagnostics.unwrap_or(&unset);
    let reporter = Reporter { diagnostics, lld: layout.relocation.lld, demangle: true };
    let error = report(par, reporter, inputs.files, inputs.resolution, &layout.relocation, failed);
    let error = error.unwrap_or_else(|| anyhow::anyhow!("internal error: no copy job failed"));
    bald_error::categorize(bald_error_core::ErrorKind::InvalidInput, error).into_anyhow()
}
