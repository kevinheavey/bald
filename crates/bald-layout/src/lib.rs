use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::Magic;
use bald_elf_types::Arch;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_got_reach::extend_far_targets;
use bald_input_cache_state::CacheRecorder;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, SectionFold};
use bald_layout_assign::assign_addresses;
use bald_layout_bin::rebin::{CodeRebin, RelaxationCycle};
use bald_layout_bin_types::{Bin, PreLayout, PreLayoutPrescan};
use bald_layout_build_options::{BuildOptions, build_options, retry::RetryOptions};
use bald_layout_errata::{self as errata, ErrataLayout};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_options::Options;
use bald_layout_placement::Deletions;
use bald_layout_relax as relax;
use bald_layout_retain::{Prepared, Retained};
use bald_layout_script_merge::TooFar;
use bald_layout_settle::SizeHints as Hints;
use bald_layout_shape::{prepare_shape, prepare_tail};
use bald_layout_types::Layout;
use bald_layout_unwind::attach_eh_frame;
use bald_layout_veneer as veneer;
use bald_resolve_types::Resolution;
use bald_script_class_spill_types::ClassSpill;
#[derive(Clone, Copy)]
pub struct LayoutInputs<'a, 'opts, 'link> {
    pub storage: &'link LinkStorage,
    pub output_transaction: &'a bald_output_io::OutputTransaction,
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub options: &'a Options<'opts>,
    pub folds: &'a [SectionFold],
}
/// Rounds of planning stubs again because room for them made inputs spill.
/// Each round moves more of a class's members on, most of them all at once.
const SPILL_ROUNDS: usize = 64;

fn unsettled_spills() -> anyhow::Error {
    bald_error::invalid_invocation("section class spills and the stubs they need did not converge")
}
type KeptBin<'link> = bald_par::Mutex<Option<std::sync::Arc<Bin<'link>>>>;
/// Shared by every pass for the same input set and script choices.
struct LayoutPlan<'a, 'opts, 'link> {
    par: &'a bald_par::Par,
    diagnostics: &'a Diagnostics,
    cache: CacheRecorder<'link>,
    inputs: LayoutInputs<'a, 'opts, 'link>,
    kept_bin: &'a KeptBin<'link>,
    options: BuildOptions<'a>,
    retry: RetryOptions,
}
pub fn compute<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    cache: CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    pre: Option<PreLayout<'link>>,
) -> bald_error_core::Result<Layout<'link>> {
    let branch_to_branch = inputs.options.target.branch_to_branch && !inputs.options.image.relocatable;
    let (files, relax) = (inputs.files, inputs.options.target.relax);
    let script = inputs.options.script.sections;
    let malformed = ErrorKind::InvalidInput;
    let kept = KeptBin::default();
    let mut layout = compute_impl(par, diagnostics, cache, inputs, resolution, pre, (None, None, &[]), &kept)
        .with_kind(malformed)?;
    let mut far = rustc_hash::FxHashSet::default();
    while extend_far_targets(par, files, resolution, &layout, script, relax, &mut far).with_kind(malformed)? {
        drop(layout);
        layout = compute_impl(par, diagnostics, cache, inputs, resolution, None, (Some(&far), None, &[]), &kept)
            .with_kind(malformed)?;
    }
    if bald_ppc64_toc_plan::may_need(&layout)
        && !inputs.options.image.control.no_multi_toc
        && let Some(tocs) = plan_tocs(par, inputs, resolution, &layout).with_kind(malformed)?
    {
        drop(layout);
        let tocs = std::sync::Arc::new(tocs);
        layout = compute_impl(par, diagnostics, cache, inputs, resolution, None, (None, Some(&tocs), &[]), &kept)
            .with_kind(malformed)?;
    }
    // Only now: a layout that another replaced takes its warnings with it.
    diagnostics.report(std::mem::take(&mut layout.warnings));
    if inputs.options.image.noinhibit_exec {
        bald_reloc_recovery::preflight::discarded(
            diagnostics,
            inputs.options.dynamic.lld_exports,
            inputs.storage,
            files,
            &mut layout,
        )
        .with_kind(malformed)?;
    }
    if branch_to_branch || !layout.relocations.x86_jump_flips.is_empty() {
        bald_branch_chain::optimize(par, files, resolution, &mut layout, branch_to_branch)
            .with_kind(ErrorKind::InvalidInput)?;
    }
    if let Some(overlap) = layout.script.overlap.take() {
        let error = bald_error::settled_layout("", overlap.as_bytes());
        match script.is_some_and(|script| script.noinhibit_exec) {
            true => diagnostics.warn(format_args!("{error}")),
            false => return Err(error).with_kind(malformed),
        }
    }
    if inputs.options.target.arch.relaxes_code()
        && !inputs.options.script.sections.is_some_and(|script| script.noinhibit_exec && !script.lld)
    {
        bald_layout_script_regions::check_spent(&layout.script.script_regions)
            .with_kind(ErrorKind::InvalidInvocation)?;
    }
    // Reported once, from the final layout: thunk and relaxation passes lay out again.
    let report = inputs.options.image.cet.execute_only_report;
    if report != bald_args_elf::CetReport::None {
        let (sections, arch) = (&layout.sections, inputs.options.target.arch);
        let inputs = (files, sections.placements.as_slice(), inputs.folds);
        bald_arm_purecode::report(diagnostics, inputs, (&sections.outsecs, &sections.order), report, arch)
            .with_kind(malformed)?;
    }
    Ok(layout)
}
/// The TOCs of a ppc64 link whose small-model code cannot reach all of
/// `layout`'s one.
#[cold]
fn plan_tocs<'link>(
    par: &bald_par::Par,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
) -> Result<Option<bald_ppc64_tocs::Plan>> {
    let Some(calls) = bald_layout_veneer_view::of(layout, resolution).ppc64 else { return Ok(None) };
    let scripted = inputs.options.script.sections.is_some();
    bald_ppc64_toc_plan::plan(par, inputs.files, resolution, layout, calls, (inputs.folds, scripted))
}
/// What an earlier layout found that this one needs: the x86 GOT targets out
/// of reach of relaxed loads, the ppc64 TOCs, or the output sections whose
/// mergeable inputs stay apart ([`TooFar`]).
type Replan<'a> = (
    Option<&'a rustc_hash::FxHashSet<bald_got_key::GotTarget>>,
    Option<&'a std::sync::Arc<bald_ppc64_tocs::Plan>>,
    &'a [OutputSectionId],
);
#[expect(clippy::too_many_arguments, reason = "one layout's inputs and what an earlier one found")]
fn compute_impl<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    cache: CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    mut pre: Option<PreLayout<'link>>,
    (far_got, tocs, apart): Replan<'_>,
    kept_bin: &KeptBin<'link>,
) -> Result<Layout<'link>> {
    let layout = bald_script_type_choices::settle(
        inputs.options.script.sections,
        resolution,
        inputs.files,
        |resolution, before| {
            bald_layout_build_options::binding_policy(inputs.options).script_types_change_scan(
                inputs.files,
                resolution,
                before,
            )
        },
        |resolution| {
            let mut options = build_options(inputs.options);
            options.scan.x86_far_got = far_got;
            options.scan.ppc64_tocs = tocs;
            options.dynamic.scan.ppc64_tocs = tocs;
            options.bin_finish.script_apart = apart;
            let retry = bald_layout_build_options::retry::options(inputs.options);
            LayoutPlan { par, diagnostics, cache, inputs, kept_bin, options, retry }.compute(resolution, pre.take())
        },
    );
    if let Some(section) = too_far(&layout).filter(|section| !apart.contains(section)) {
        let apart = [apart, &[section]].concat();
        return compute_apart(par, diagnostics, cache, inputs, resolution, (far_got, tocs, &apart), kept_bin);
    }
    layout
}

/// The output section to keep apart in another layout, where one failed so.
fn too_far(layout: &Result<Layout<'_>>) -> Option<OutputSectionId> {
    layout.as_ref().err()?.downcast_ref::<TooFar>().map(|&TooFar(section)| section)
}

#[cold]
fn compute_apart<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    cache: CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    replan: Replan<'_>,
    kept_bin: &KeptBin<'link>,
) -> Result<Layout<'link>> {
    kept_bin.with(|kept| *kept = None);
    compute_impl(par, diagnostics, cache, inputs, resolution, None, replan, kept_bin)
}

type Reuse<'link> = Option<(Hints, Prepared<'link>)>;
#[derive(Clone, Copy)]
struct Stubs<'a> {
    islands: &'a bald_veneer_islands::Islands,
    patches: &'a errata::Patches,
    unwind: Option<(bald_plt_unwind_types::Hints, Option<usize>, bool)>,
}

impl<'link> LayoutPlan<'_, '_, 'link> {
    fn direct(&self) -> bool {
        let retry = self.retry;
        !retry.arch.calls_need_thunks()
            && !retry.arch.is_riscv()
            && retry.loongarch.is_none()
            && !(retry.arch == Arch::X86_64 && retry.optimize_bb_jumps)
    }

    fn set_relr_size(&self, prepared: &mut Prepared<'link>, relr: OutputSectionId, size: u64) {
        let section = &mut prepared.bin.outsecs.secs[relr];
        section.size = size;
        section.set_generated_alignment(self.retry.arch.word_size());
    }

    fn compute(&self, resolution: &mut Resolution<'link>, pre: Option<PreLayout<'link>>) -> Result<Layout<'link>> {
        let pack_relative_relocs = self.inputs.options.dynamic.pack_relative_relocs;
        let (par, inputs) = (self.par, &self.inputs);
        let entry_size = bald_layout_records::relr::EntrySize::of(self.retry.arch);
        if pack_relative_relocs && self.direct() {
            let mut prepared = self.prepare(resolution, &Deletions::default(), pre, Hints::NONE)?;
            let relr = (prepared.shape.dyn_info.as_ref()).and_then(|d| d.layout.relr_dyn_sec);
            let finish_with = |prepared, strip, res: &mut Resolution<'link>| {
                self.finish(self.assign_options(strip), res, prepared, None, Deletions::default())
            };
            if let Some(relr) = relr {
                let full =
                    |res: &mut Resolution<'link>| finish_with(prepared.duplicate(par, inputs.storage), true, res);
                let planner = bald_layout_relr_plan::Planner::new(self.diagnostics, inputs.storage, entry_size);
                let sections = self.assign_options(true).sections;
                let size =
                    planner.relr_size(par, (inputs.files, inputs.folds), sections, resolution, &prepared, full)?;
                self.set_relr_size(&mut prepared, relr, size);
            }
            let layout = finish_with(prepared, false, resolution)?;
            return bald_layout_settle::settle(par, inputs.files, resolution, layout, entry_size, |res, hints| {
                self.compute_inner(res, None, hints, &mut None)
            });
        }
        let mut reuse = None;
        let l0 = self.compute_inner(resolution, pre, Hints::NONE, &mut reuse)?;
        bald_layout_settle::settle(par, inputs.files, resolution, l0, entry_size, |res, hints| {
            self.compute_inner(res, None, hints, &mut reuse)
        })
    }
    fn compute_inner(
        &self,
        resolution: &mut Resolution<'link>,
        pre: Option<PreLayout<'link>>,
        hints: Hints,
        reuse: &mut Reuse<'link>,
    ) -> Result<Layout<'link>> {
        let direct = self.direct();
        let (par, inputs, options) = (self.par, &self.inputs, &self.options);
        let same_base =
            |old: &Hints| Hints { eh_count: None, ..old.clone() } == Hints { eh_count: None, ..hints.clone() };
        let base = match reuse.as_ref().filter(|(old, _)| direct && same_base(old)) {
            Some((_, base)) => base.replayable_copy(par, inputs.storage),
            None => {
                *reuse = None;
                let base = self.prepare_base(resolution, &Deletions::default(), pre, hints.clone())?;
                if direct
                    && !bald_input_cache_state::incremental_enabled(self.cache.read())
                    && base.may_recount(options.assign.sections.lld)
                {
                    *reuse = Some((hints.clone(), base.replayable_copy(par, inputs.storage)));
                }
                base
            }
        };
        let prepared = prepare_tail(par, self.diagnostics, inputs.files, options, resolution, base, hints.eh_count)?;
        if direct {
            return self.finish(self.assign_options(false), resolution, prepared, None, Deletions::default());
        }
        self.compute_retry(resolution, prepared, hints)
    }
    #[inline(never)]
    fn compute_retry(
        &self,
        resolution: &mut Resolution<'link>,
        prepared: Prepared<'link>,
        hints: Hints,
    ) -> Result<Layout<'link>> {
        let (par, files, retry) = (self.par, self.inputs.files, self.retry);
        let long = retry.arch.calls_need_thunks()
            && prepared.bin.outsecs.alloc_size().saturating_mul(2) >= retry.aarch64_branch_range.unsigned_abs();
        let errata = errata::selected(par, (retry.arch, self.inputs.dsos, resolution), retry.errata, retry.cortex_a8);
        let rebin = ((retry.arch.is_riscv() && retry.relax) || retry.loongarch.is_some())
            .then(|| {
                let b = &self.inputs;
                let o = &self.options;
                CodeRebin::new(b.storage, self.cache, files, b.discarded, o.bin_core, &o.bin_finish)
            })
            .flatten();
        let mut retained = Retained {
            prepared: (long || rebin.is_some()).then(|| prepared.duplicate(par, self.inputs.storage)),
            keep: errata.any(),
            class_spills: Vec::new(),
        };
        let mut options = self.assign_options(long);
        // LoongArch relaxation plans on this layout, valuing only what code reads.
        options.lazy_local_values |= retry.loongarch.is_some();
        let layout = self.finish(options, resolution, prepared, None, Deletions::default())?;
        if retry.arch == Arch::X86_64 && retry.optimize_bb_jumps {
            return self.relax_basic_blocks(resolution, layout, hints);
        }
        let script = self.options.assign.sections.script;
        let deletions = if retry.arch.is_riscv() {
            let plt = bald_veneer_calls::SharedPlt::of(resolution, &layout);
            let outsecs = &layout.sections.outsecs;
            let entry = plt.map(|plt| move |file, global| plt.entry(outsecs, file, global));
            let entry = entry.as_ref().map(|entry| entry as &(dyn Fn(_, _) -> _ + Sync));
            Some(relax::plan_layout(
                par,
                (files, resolution),
                &layout,
                ((retry.pinned, retry.addressed), retry.relax, script),
                entry,
                self.inputs.folds,
            )?)
        } else if let Some(relax) = retry.loongarch {
            Some(bald_layout_relax_loongarch64::plan_layout(
                par,
                files,
                resolution,
                &layout,
                relax,
                ((retry.pinned, retry.addressed), script),
            )?)
        } else {
            None
        };
        if let Some(deletions) = deletions {
            return self.relax_layout(resolution, layout, hints, retained.prepared.take().zip(rebin), deletions);
        }
        if !retry.arch.calls_need_thunks() {
            return Ok(layout);
        }
        let relr = layout.dynamic.info.as_ref().and_then(|d| d.layout.relr_dyn_sec);
        if let (Some(relr), Some(prepared), 0) = (relr, retained.prepared.as_mut(), hints.relr) {
            let entry_size = bald_layout_records::relr::EntrySize::of(retry.arch);
            let size = bald_relr_collect::relr_words(par, files, resolution, &layout, entry_size)?.len() as u64
                * entry_size.bytes();
            self.set_relr_size(prepared, relr, size);
        }
        let mut patches = errata::Patches::default();
        let mut layout = self.thunk_layout(resolution, (layout, long), &mut retained, &patches, &hints)?;
        let errata = errata::settled(errata, retry.cortex_a8, layout.target.arm_v7a);
        if errata.any() {
            let mut respilled = false;
            for spill_rounds in 0.. {
                if !patches.scan(par, files, ErrataLayout::of(&layout, resolution), errata)? && !respilled {
                    break;
                }
                let mut prepared = match retained.take(par, &mut layout, self.inputs.storage) {
                    Some(prepared) => prepared,
                    None => self.prepare(resolution, &Deletions::default(), None, hints.clone())?,
                };
                bald_script_class_spill::replay(&retained.class_spills, &mut prepared.bin)?;
                let range = errata::stub_range(errata, retry.aarch64_branch_range);
                let view = ErrataLayout::of(&layout, resolution);
                patches.plan(par, files, view, &prepared.bin, range)?;
                let planning = self.island_build(
                    resolution,
                    (Some(prepared), &retained.class_spills),
                    &bald_veneer_islands::Islands::default(),
                    &patches,
                    long,
                    &hints,
                )?;
                // Stubs planned on inputs that then spilled are planned again.
                let known = retained.class_spills.len();
                layout = match retained.respilled(&planning) {
                    true => planning,
                    false => self.thunk_layout(resolution, (planning, long), &mut retained, &patches, &hints)?,
                };
                respilled = retained.class_spills.len() > known;
                if respilled && spill_rounds >= SPILL_ROUNDS {
                    return Err(unsettled_spills());
                }
            }
            let view = ErrataLayout::of(&layout, resolution);
            layout.relocations.erratum_patches = patches.resolve(files, view, errata.a53_843419_adr)?;
        }
        bald_arm_mapping::map_stubs(
            par,
            &mut layout,
            self.inputs.storage,
            (files, resolution),
            !self.options.assign.strip_all || self.options.assign.sections.emit_relocs,
        );
        Ok(layout)
    }
    /// Give `planning` the thunks it needs. Where room for them makes inputs
    /// spill that `patches` were planned around, the layout returned is a
    /// draft, and `retained` holds more spills than before.
    fn thunk_layout(
        &self,
        resolution: &mut Resolution<'link>,
        (mut planning, stripped): (Layout<'link>, bool),
        retained: &mut Retained<'link>,
        patches: &errata::Patches,
        hints: &Hints,
    ) -> Result<Layout<'link>> {
        let (par, files, storage) = (self.par, self.inputs.files, self.inputs.storage);
        let legacy_thumb =
            planning.target.arch.is_arm() && !bald_elf_arm::branch::has_j1j2(planning.target.arm_cpu_arch);
        let ranges = veneer::branch_reach(self.retry.aarch64_branch_range, legacy_thumb);
        let range = ranges.ordinary();
        let mut attempt = veneer::Planning::SkipNear;
        let mut spill_rounds = 0;
        retained.respilled(&planning);
        let (islands, mut layout) = loop {
            let stub_ends = patches.stub_ends(files, &planning.sections.placements);
            let view = bald_layout_veneer_view::of(&planning, resolution);
            let Some(veneer_plan) = veneer::plan(par, files, view, ranges, attempt, (&stub_ends, self.inputs.folds))?
            else {
                if !stripped {
                    return Ok(planning);
                }
                let prepared = retained.take(par, &mut planning, storage);
                return self.island_build(
                    resolution,
                    (prepared, &retained.class_spills),
                    &bald_veneer_islands::Islands::default(),
                    patches,
                    false,
                    hints,
                );
            };
            let islands = veneer_plan.islands().clone();
            let prepared = retained.take(par, &mut planning, storage);
            drop(planning);
            let mut layout =
                self.island_build(resolution, (prepared, &retained.class_spills), &islands, patches, false, hints)?;
            let view = bald_layout_veneer_view::of(&layout, resolution);
            let next = if retained.respilled(&layout) {
                // The plan's positions are from before those spills.
                if !patches.is_empty() {
                    return Ok(layout);
                }
                spill_rounds += 1;
                if spill_rounds > SPILL_ROUNDS {
                    return Err(unsettled_spills());
                }
                attempt
            } else if let Some(route) = veneer::route(par, files, view, range, &veneer_plan, &islands)? {
                let routed = (&veneer_plan, islands, route);
                match self.settle_islands(resolution, &mut layout, routed, range, retained, patches, hints) {
                    Ok(islands) => break (islands, layout),
                    // Only a script moves a veneer out of its branches' reach.
                    Err(error)
                        if attempt == veneer::Planning::Roomy || self.options.assign.sections.script.is_none() =>
                    {
                        return Err(error);
                    }
                    Err(_) => veneer::Planning::Roomy,
                }
            } else {
                attempt.after_route().ok_or_else(|| {
                    bald_error::internal("aarch64 thunks could not route a plan covering every branch")
                })?
            };
            // The globals' values are this layout's now: plan again on them
            // and the sections of one without islands.
            attempt = next;
            let prepared = retained.take(par, &mut layout, storage);
            let none = bald_veneer_islands::Islands::default();
            planning =
                self.island_build(resolution, (prepared, &retained.class_spills), &none, patches, stripped, hints)?;
            if retained.respilled(&planning) && !patches.is_empty() {
                return Ok(planning);
            }
        };
        if self.options.plt_unwind && !islands.unwind().is_empty() {
            bald_plt_unwind::ppc64_stubs::bind(&mut layout, islands.unwind().len(), hints.eh_count)?;
        }
        Ok(layout)
    }
    /// Drop the slots `route` leaves unused, where that keeps every branch
    /// in reach, and make `layout`'s veneers.
    #[expect(clippy::too_many_arguments, reason = "the state of one thunk attempt")]
    fn settle_islands(
        &self,
        resolution: &mut Resolution<'link>,
        layout: &mut Layout<'link>,
        (veneer_plan, mut islands, mut route): (
            &veneer::Plan,
            bald_veneer_islands::Islands,
            bald_veneer_islands::Route,
        ),
        range: i64,
        retained: &mut Retained<'link>,
        patches: &errata::Patches,
        hints: &Hints,
    ) -> Result<bald_veneer_islands::Islands> {
        let (par, files, storage) = (self.par, self.inputs.files, self.inputs.storage);
        if let Some(shrunk) = islands.shrink_to(&route)?
            && !islands.slack_is_negligible(&route, &layout.sections.outsecs)
        {
            let prepared = retained.take(par, layout, storage);
            *layout =
                self.island_build(resolution, (prepared, &retained.class_spills), &shrunk, patches, false, hints)?;
            let view = bald_layout_veneer_view::of(layout, resolution);
            // A script address that depends on a section's size (`ADDR - SIZEOF`)
            // can move a branch back out of range once its islands shrink:
            // keep the reserved islands then.
            let fits = |route: &bald_veneer_islands::Route| shrunk.shrink_to(route).is_ok();
            // So can an input that spills then.
            let shrunk_route = match layout.sections.class_spills.len() == retained.class_spills.len() {
                true => veneer::route(par, files, view, range, veneer_plan, &shrunk)?.filter(fits),
                false => None,
            };
            if let Some(shrunk_route) = shrunk_route {
                (islands, route) = (shrunk, shrunk_route);
            } else {
                let prepared = retained.take(par, layout, storage);
                *layout =
                    self.island_build(resolution, (prepared, &retained.class_spills), &islands, patches, false, hints)?;
                let view = bald_layout_veneer_view::of(layout, resolution);
                route = veneer::route(par, files, view, range, veneer_plan, &islands)?
                    .ok_or_else(|| bald_error::internal("restoring aarch64 thunks lengthened a branch"))?;
            }
        }
        bald_veneer_islands::finalize(
            par,
            &layout.sections.outsecs,
            &layout.sections.placements,
            &mut layout.relocations.veneers,
            &mut layout.relocations.veneer_route,
            &islands,
            &route,
            range,
        )?;
        Ok(islands)
    }
    fn island_build(
        &self,
        resolution: &mut Resolution<'link>,
        (prepared, class_spills): (Option<Prepared<'link>>, &[ClassSpill]),
        islands: &bald_veneer_islands::Islands,
        patches: &errata::Patches,
        strip: bool,
        hints: &Hints,
    ) -> Result<Layout<'link>> {
        let mut prepared = match prepared {
            Some(prepared) => prepared,
            None => self.prepare(resolution, &Deletions::default(), None, hints.clone())?,
        };
        bald_script_class_spill::replay(class_spills, &mut prepared.bin)?;
        let unwind = self.options.plt_unwind.then_some((hints.plt_unwind, hints.eh_count, self.options.eh_frame_hdr));
        let stubs = Stubs { islands, patches, unwind };
        self.finish(self.assign_options(strip), resolution, prepared, Some(stubs), Deletions::default())
    }
    fn assign_options(&self, strip: bool) -> bald_layout_assign::AssignOptions<'_> {
        bald_layout_assign::AssignOptions {
            // A stripped layout is a disposable plan: AArch64 thunk planning reads
            // only branch targets' values, and RELR sizing (the only stripped pass
            // without thunks) reads none.
            lazy_local_values: strip && (self.retry.arch.is_aarch64() || !self.retry.arch.calls_need_thunks()),
            strip_all: self.options.assign.strip_all || strip,
            ..self.options.assign
        }
    }
    fn relax_basic_blocks(
        &self,
        resolution: &mut Resolution<'link>,
        mut layout: Layout<'link>,
        hints: Hints,
    ) -> Result<Layout<'link>> {
        let par = self.par;
        let mut cycle = RelaxationCycle::new(layout.relocations.deletions.clone());
        let candidates = bald_bb_jumps::Candidates::of(par, self.inputs.files);
        loop {
            let folds = (self.inputs.folds, &candidates);
            let next = bald_bb_jumps::plan(par, self.inputs.files, resolution, &layout, folds)?;
            if next.deletions == layout.relocations.deletions {
                layout.relocations.x86_jump_flips = next.flips;
                return Ok(layout);
            }
            anyhow::ensure!(!cycle.repeats(&next.deletions), "basic-block relaxation does not converge");
            layout = self.build(resolution, next.deletions, None, hints.clone())?;
        }
    }
    fn relax_layout(
        &self,
        resolution: &mut Resolution<'link>,
        mut unrelaxed: Layout<'link>,
        hints: Hints,
        rebin: Option<(Prepared<'link>, CodeRebin<'_, 'link>)>,
        dels: Deletions,
    ) -> Result<Layout<'link>> {
        // A draft whose locals went unvalued (`compute_retry`) is only a plan.
        let complete = |layout: Layout<'link>, resolution: &mut Resolution<'link>| match layout.symbols.lazy_locals {
            false => Ok(layout),
            true => self.build(resolution, layout.relocations.deletions, None, hints.clone()),
        };
        if bald_layout_relax_drift::align::needed(&unrelaxed) {
            let settled = bald_layout_relax_drift::align::settle(self.inputs.files, unrelaxed, dels, |dels| {
                self.build(resolution, dels, None, hints.clone())
            })?;
            return complete(settled, resolution);
        }
        if !dels.changes_size() {
            unrelaxed.relocations.deletions = dels;
            return complete(unrelaxed, resolution);
        }
        let prepared = match rebin {
            Some((first, rebin)) => rebin
                .rebin_if(self.par, &dels, first.bin, &mut unrelaxed.sections.merge_writes, |files, deletions| {
                    first.shape.can_rebin(files, deletions)
                })?
                .map(|bin| Prepared { bin, shape: first.shape, jump_sites: first.jump_sites }),
            None => None,
        };
        drop(unrelaxed);
        self.build(resolution, dels, prepared, hints)
    }
    /// Lay out once: bin, shape, then assign addresses, with no stubs.
    fn build(
        &self,
        resolution: &mut Resolution<'link>,
        deletions: Deletions,
        prepared: Option<Prepared<'link>>,
        hints: Hints,
    ) -> Result<Layout<'link>> {
        let prepared = match prepared {
            Some(prepared) => prepared,
            None => self.prepare(resolution, &deletions, None, hints)?,
        };
        self.finish(self.options.assign, resolution, prepared, None, deletions)
    }
    fn prepare(
        &self,
        resolution: &mut Resolution<'link>,
        deletions: &Deletions,
        pre: Option<PreLayout<'link>>,
        hints: Hints,
    ) -> Result<Prepared<'link>> {
        let eh_count = hints.eh_count;
        let base = self.prepare_base(resolution, deletions, pre, hints)?;
        prepare_tail(self.par, self.diagnostics, self.inputs.files, &self.options, resolution, base, eh_count)
    }
    /// `prepare` up to the `.eh_frame_hdr` row count, which it leaves unapplied.
    fn prepare_base(
        &self,
        resolution: &mut Resolution<'link>,
        deletions: &Deletions,
        pre: Option<PreLayout<'link>>,
        hints: Hints,
    ) -> Result<Prepared<'link>> {
        bald_layout_dyn_version_nodes::reset(resolution);
        let (par, diagnostics, cache) = (self.par, self.diagnostics, self.cache);
        let (inputs, options) = (&self.inputs, &self.options);
        let LayoutInputs { storage, output_transaction, files, dsos, discarded, .. } = *inputs;
        let bin_core = options.bin_core;
        let bin_finish = options.bin_finish;
        let mut scan_options = options.scan;
        scan_options.prepare.diagnostics = Some(diagnostics);
        let mut dynamic_options = options.dynamic;
        dynamic_options.selection.diagnostics = Some(diagnostics);
        bald_layout_dyn_weak::settle_dropped(
            par,
            files,
            dsos,
            resolution,
            dynamic_options.selection,
            scan_options.prepare.dynamic_undefined_weak,
        )?;
        let bin_inputs = bald_layout_bin::BinInputs {
            storage,
            output_transaction,
            diagnostics,
            cache,
            objects: (files, dsos),
            resolution,
            core_options: bin_core,
            finish_options: bin_finish,
            folds: inputs.folds,
            deletions,
        };
        let serial = rayon::current_num_threads() == 1;
        // A far-target relayout bins exactly as the first layout did.
        let duplicate = |bin: &Bin<'link>| {
            let mut copy = bin.duplicate(par, storage);
            copy.merge_writes = bin.merge_writes.par_clone(par);
            copy
        };
        if options.scan.x86_far_got.is_some()
            && let Some(kept) = self.kept_bin.with(|kept| kept.clone())
        {
            let bin = duplicate(&kept);
            drop(kept);
            let mut scan_prepare =
                bald_layout_dyn_scan::scan_prepare(par, files, dsos, resolution, scan_options.prepare)?;
            bald_layout_build_options::exports::check(
                par,
                &mut scan_prepare,
                (files, dsos),
                resolution,
                (discarded, inputs.folds),
                (bin_finish.gc_sections, &dynamic_options),
            )?;
            let flags: Vec<u64> = bin.outsecs.secs.iter().map(|s| s.flags).collect();
            let views: Vec<_> = bin.placements.iter().map(bald_layout_placement::ScanTargets::new).collect();
            let scanned = bald_layout_dyn_scan::scan_pre(
                par,
                files,
                dsos,
                resolution,
                &views,
                &flags,
                scan_options,
                Some(scan_prepare),
            );
            return prepare_shape(
                par,
                diagnostics,
                (storage, files, dsos, inputs.folds),
                options,
                resolution,
                deletions,
                hints,
                (bin, scanned?),
                dynamic_options,
            );
        }
        let (core, scan_prepare) = bald_join::join(
            par,
            serial,
            |par| {
                let (class, merge) = match pre {
                    Some(PreLayout::Core(c)) => return Ok(*c),
                    Some(PreLayout::Pre(pre)) => {
                        let PreLayoutPrescan { class, merge } = *pre;
                        (Some(class), merge.map(bald_layout_bin_core::MergePreparation::Deduplicated))
                    }
                    None => (None, None),
                };
                bald_layout_bin_core::bin_core(
                    par,
                    Some(diagnostics),
                    storage,
                    cache,
                    files,
                    discarded,
                    bin_core,
                    deletions,
                    class,
                    merge,
                )
            },
            |par| bald_layout_dyn_scan::scan_prepare(par, files, dsos, resolution, scan_options.prepare),
        );
        let mut core = core?;
        let mut scan_prepare = scan_prepare?;
        bald_layout_build_options::exports::check(
            par,
            &mut scan_prepare,
            (files, dsos),
            resolution,
            (discarded, inputs.folds),
            (bin_finish.gc_sections, &dynamic_options),
        )?;
        let flags: Vec<u64> = core.outsecs.secs.iter().map(|s| s.flags).collect();
        let scan_order = bald_layout_script_merge::scan_order(
            bin_finish.script.is_some(),
            bin_finish.sframe_relocation.is_some() && core.outsecs.by_name.contains_key(&b".sframe"[..]),
            files.iter().zip(&core.placements).flat_map(|(object, places)| {
                object
                    .sections
                    .iter()
                    .zip(places.iter())
                    .map(|(header, place)| (header.sh_flags, place.out_sec.output_section().is_some()))
            }),
        );
        let mut placements = std::mem::take(&mut core.placements);
        // SAFETY: placements remains alive outside both jobs, even on error.
        // Neither job replaces a table or resizes its boxed slice.
        // scan_order runs the scan first when scripts or SFrame can change targets.
        // Concurrent layout changes only offsets, which ScanTargets never reads.
        let views = unsafe { bald_layout_placement::ScanTargets::during_layout(&placements) };
        let (bin_res, scan_res) = bald_join::ordered(
            par,
            serial,
            scan_order,
            |par| bald_layout_bin::bin_finish(par, bin_inputs, core, &mut placements),
            |par| {
                bald_layout_dyn_scan::scan_pre(
                    par,
                    files,
                    dsos,
                    resolution,
                    &views,
                    &flags,
                    scan_options,
                    Some(scan_prepare),
                )
            },
        );
        let mut bin = bin_res?;
        bin.placements = placements;
        // The far-target check (`bald_got_reach`) walks relocations only for an
        // image spanning most of rel32's reach or holding a large symbol value:
        // one parse found, or a label deep in a giant (debug) section.
        let large = bald_input_types::symbol_flags::SMALL_ADDRESS_LIMIT;
        if options.scan.x86_far_got.is_none()
            && options.scan.arch == Arch::X86_64
            && (files.iter().any(|file| file.symbol_features.has_large_offset())
                || bin.outsecs.secs.iter().any(|s| s.size >= large)
                || bin.outsecs.alloc_size() >= 7 << 28)
        {
            let copy = std::sync::Arc::new(duplicate(&bin));
            self.kept_bin.with(|kept| *kept = Some(copy));
        }
        prepare_shape(
            par,
            diagnostics,
            (storage, files, dsos, inputs.folds),
            options,
            resolution,
            deletions,
            hints,
            (bin, scan_res?),
            dynamic_options,
        )
    }
    fn finish(
        &self,
        assign: bald_layout_assign::AssignOptions<'_>,
        resolution: &mut Resolution<'link>,
        prepared: Prepared<'link>,
        stubs: Option<Stubs<'_>>,
        mut deletions: Deletions,
    ) -> Result<Layout<'link>> {
        let (par, diagnostics, cache, inputs) = (self.par, self.diagnostics, self.cache, &self.inputs);
        let Prepared { mut bin, mut shape, jump_sites } = prepared;
        let tocs = self.options.scan.ppc64_tocs;
        if let Some(tocs) = tocs {
            bald_ppc64_toc_plan::open(tocs, &mut bin);
        }
        if let Some(stubs) = stubs {
            if let Some(proof) = &mut shape.eh.header_proof {
                proof.exact = true;
            }
            let islands = stubs.islands;
            bin.class_spills.stubs =
                !(islands.sections.is_empty() && islands.pads.sections().is_empty() && stubs.patches.is_empty());
            stubs.patches.apply(par, inputs.files, &mut bin);
            let mut groups = stubs.islands.groups();
            groups.extend(stubs.patches.stub_starts(inputs.files, &bin.placements));
            let joined = bald_arm_exidx::follows_script(assign.sections.script);
            bald_arm_exidx::reserve_thunks(par, inputs.files, &mut bin, &groups, joined);
            stubs.islands.apply(par, &mut bin);
            stubs.patches.apply_leads(&mut bin);
            if let Some((hints, exact_count, header)) = stubs.unwind
                && !stubs.islands.unwind().is_empty()
            {
                bald_plt_unwind::ppc64_stubs::reserve(
                    &mut shape.eh,
                    stubs.islands.unwind(),
                    assign.finish.target.ppc64_power10_stubs,
                    assign.finish.target.arch.big_endian(),
                    hints,
                )?;
                if let Some(count) = exact_count {
                    shape.eh.fde_count = count;
                }
                (shape.eh_sec, shape.eh_hdr_sec) =
                    attach_eh_frame(&mut bin.outsecs, &mut shape.eh, header, assign.sections.lld, resolution, None);
            }
        }
        bald_layout_placement::apply_folds(par, &mut bin.placements, inputs.folds);
        deletions.absorb(std::mem::take(&mut bin.arm_exidx_deletions));
        let lazy_locals = assign.lazy_local_values && !deletions.moves_symbols();
        let stripped_debug = assign.stripped_debug.with_masks(inputs.discarded);
        let mut assign = bald_layout_assign::AssignOptions { lazy_local_values: lazy_locals, stripped_debug, ..assign };
        // LLD's `-n` leaves out PT_INTERP and the program headers, and then a program that needs its loader
        // crashes. `-N` gives the same single segment, but keeps both.
        let mut unpaged;
        if assign.sections.lld && assign.sections.image.magic == Magic::NMagic && shape.needs_loader() {
            unpaged = assign.sections.image.clone();
            unpaged.magic = Magic::OMagic;
            assign.sections.image = &unpaged;
        }
        let held = diagnostics.held();
        let assigned = assign_addresses(
            par,
            bald_layout_assign::AssignInputs {
                storage: inputs.storage,
                diagnostics: &held,
                objects: (inputs.files, inputs.dsos),
                options: assign,
                deletions,
                folds: inputs.folds,
                incremental_recording: bald_input_cache_state::incremental_enabled(cache.read()),
            },
            resolution,
            bin,
            shape,
        );
        // The layout that replaces a [`TooFar`] one repeats what this one reported.
        let mut layout = assigned.inspect_err(|error| {
            if !error.is::<TooFar>() {
                diagnostics.report_failure(&held);
            }
        })?;
        layout.warnings = held.take_retained_diagnostics();
        layout.relocations.jump_sites = jump_sites;
        layout.symbols.lazy_locals = lazy_locals;
        if let Some(tocs) = tocs {
            bald_ppc64_toc_plan::resolve(tocs, inputs.storage, resolution, &mut layout)?;
        }
        Ok(layout)
    }
}
