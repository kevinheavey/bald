//! The dynamic shape and unwind tables of a binned layout, between binning
//! and address assignment.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_elf_types::SHF_ALLOC;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, SectionFold};
use bald_layout_build_options::BuildOptions;
use bald_layout_placement::Deletions;
use bald_layout_retain::Prepared;
use bald_layout_settle::SizeHints as Hints;
use bald_layout_unwind::attach_eh_frame;
use bald_resolve_types::Resolution;

mod deferred;

/// The link's storage, objects, shared objects and section folds.
pub type ObjectInputs<'a, 'link> =
    (&'link LinkStorage, &'a [FileRef<'link>], &'a [bald_dynamic::SharedObject<'link>], &'a [SectionFold]);

/// A layout's preparation past binning and the relocation scan: its
/// dynamic shape, unwind tables and jump sites.
#[expect(clippy::too_many_arguments, reason = "Independent layout phase inputs")]
pub fn prepare_shape<'d, 'link>(
    par: &bald_par::Par,
    diagnostics: &'d Diagnostics,
    (storage, files, dsos, folds): ObjectInputs<'_, 'link>,
    options: &BuildOptions<'_>,
    resolution: &mut Resolution<'link>,
    deletions: &Deletions,
    hints: Hints,
    (mut bin, scanned): (bald_layout_bin_types::Bin<'link>, bald_layout_dyn_scan::ScanPre),
    mut dynamic_options: bald_layout_dyn_options::DynamicOptions<'d>,
) -> Result<Prepared<'link>> {
    let serial = rayon::current_num_threads() == 1;
    let bin_finish = options.bin_finish;
    let scan_options = options.scan;
    let eh_frame_hdr = options.eh_frame_hdr;
    let output = &mut dynamic_options.output;
    let lld = output.policy.lld_exports;
    output.ibt_plt |= bin.metadata.landing_pads;
    bin.metadata.landing_pads |= output.ibt_plt;
    output.arm_thumb = bin.metadata.arm_thumb(output.arch);
    if let Some(arm) = bin.metadata.arm_attributes {
        output.interp = arm.interpreter(output.interp, output.policy.interp_given, lld);
    }
    dynamic_options.info.diagnostics = Some(diagnostics);
    dynamic_options.selection.diagnostics = Some(diagnostics);
    let unresolved = dynamic_options.selection.unresolved;
    if dynamic_options.selection.lld && unresolved.undef_action == bald_args_elf::UndefAction::Warn {
        deferred::settle_surviving(diagnostics, files, resolution, &bin.placements, &scanned.per_file_got);
    }
    let shape_pre = Some(scanned);
    if let Some(bases) = hints.absolute.as_deref() {
        bald_layout_settle::relocations::seed_bases(&mut bin, bases)?;
    }
    let scans = |par: &bald_par::Par, state: &Resolution| {
        bald_layout_settle::scans::collect(
            par,
            diagnostics,
            files,
            state,
            &bin.placements,
            bald_eh_frame_policy::Policy {
                lld,
                pic: dynamic_options.output.pie || dynamic_options.output.shared,
                header: eh_frame_hdr,
                implied: options.eh_frame_hdr_implied,
            },
            (options.scan.arch, options.branch_sites, &bin.eh_frame_inputs, serial),
        )
    };
    let shape_for = |par: &bald_par::Par, access| {
        bald_layout_dyn::build_dynamic_shape(
            par,
            files,
            dsos,
            access,
            &mut bin.outsecs,
            &mut bin.script_plans,
            (&bin.placements, folds),
            dynamic_options,
            hints.relr,
            hints.auth_relr,
            hints.absolute.as_deref(),
            shape_pre,
            deletions,
        )
    };
    let needed = &scan_options.prepare.needed.libraries;
    let inherited_nodes =
        !lld && !dynamic_options.output.shared && bald_layout_dyn_version_nodes::needed(dsos, needed, resolution);
    let (shape, (eh, jump_sites)) = if inherited_nodes {
        let shape = shape_for(par, bald_layout_dyn_version_nodes::ResolutionAccess::Mutable(storage, resolution));
        (shape, scans(par, resolution))
    } else {
        bald_join::join(
            par,
            serial,
            |par| shape_for(par, bald_layout_dyn_version_nodes::ResolutionAccess::ReadOnly(resolution)),
            |par| scans(par, resolution),
        )
    };
    let mut shape = shape?;
    shape.settle_provides(resolution);
    if dynamic_options.output.arm_thumb
        && bin.metadata.arm_attributes.is_some_and(|a| !bald_elf_arm::branch::has_thumb2(a.cpu_arch))
        && (!shape.iplt.keys.is_empty()
            || shape.dyn_info.as_ref().is_some_and(|info| info.layout.plt.entries().is_some()))
    {
        return Err(bald_error::unsupported("Thumb-1 PLT/IPLT generation is not supported"));
    }
    if shape.dyn_info.as_ref().is_some_and(|info| info.layout.input_relocations.is_some()) {
        bald_layout_dyn_claims::refresh(&bin.script_plans, &mut bin.outsecs, &mut bin.placements)?;
    }
    if let (Some(note), Some(info)) = (&mut bin.metadata.gnu_property, &shape.dyn_info) {
        bald_gnu_properties::finish_bindings(
            &mut note.value,
            bin_finish.cet.indirect_extern_access,
            !info.metadata.copies.is_empty() || info.metadata.canonical_plts.iter().next().is_some(),
        );
    }
    if scan_options.prepare.dynamic_undefined_weak == Some(false) {
        bald_layout_dyn_weak::settle(resolution, &shape.global_flags);
    }
    let mut eh = eh?;
    eh.wide_hdr = hints.wide_eh_frame_hdr;
    if options.plt_unwind {
        bald_plt_unwind::prepare(
            &mut eh,
            shape.dyn_info.as_ref(),
            files,
            &bin.outsecs.secs,
            (options.scan.arch, hints.plt_unwind),
            options.assign.finish.target.ppc64_power10_stubs,
        )?;
    }
    let jump_sites = jump_sites?;
    shape.eh = eh;
    Ok(Prepared { bin, shape, jump_sites })
}
/// The rest of a layout's preparation from the `.eh_frame_hdr` row count
/// on: the only part a settled count changes, so a relayout can replay it
/// on a copy.
pub fn prepare_tail<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    options: &BuildOptions<'_>,
    resolution: &Resolution<'link>,
    prepared: Prepared<'link>,
    eh_count: Option<usize>,
) -> Result<Prepared<'link>> {
    let Prepared { mut bin, mut shape, jump_sites } = prepared;
    let mut eh = std::mem::take(&mut shape.eh);
    (shape.eh_sec, shape.eh_hdr_sec) = attach_eh_frame(
        &mut bin.outsecs,
        &mut eh,
        options.eh_frame_hdr,
        options.assign.sections.lld,
        resolution,
        eh_count,
    );
    if shape.eh_sec.is_none() && bald_layout_unwind::referenced(files, &bin.placements)? {
        shape.eh_sec = Some(bin.outsecs.get_default_sec(b".eh_frame", SHF_ALLOC, bald_elf_types::SHT_PROGBITS));
    }
    // LLD creates the synthetic before INSERT resolution, even without frames.
    // Retain only its empty position: no search table or program header exists.
    if options.assign.sections.lld
        && options.eh_frame_hdr
        && shape.eh_hdr_sec.is_none()
        && options
            .assign
            .sections
            .script
            .is_some_and(|script| script.insert_groups().any(|(insert, _)| insert.anchor_bytes() == b".eh_frame_hdr"))
    {
        bin.outsecs.get_default_sec(b".eh_frame_hdr", SHF_ALLOC, bald_elf_types::SHT_PROGBITS);
    }
    bald_eh_dynamic::trim(&mut shape, &mut bin.outsecs, &eh, files, &bin.placements, diagnostics)?;
    bald_plt_unwind::sframe(options.scan.arch, &mut bin.metadata, &mut bin.outsecs.secs, shape.dyn_info.as_ref());
    bald_layout_bin_hosted::place_after(par, &mut bin, options.assign.sections.lld)?;
    shape.eh = eh;
    Ok(Prepared { bin, shape, jump_sites })
}
