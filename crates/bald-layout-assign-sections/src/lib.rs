use anyhow::{Context, Result};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::Magic;
use bald_args_elf::Magic::{NMagic, OMagic};
use bald_elf_types::{Arch, PT_TLS, SHF_ALLOC, SHF_TLS, SHF_WRITE};
use bald_input_types::{FileRef, SectionFold};
use bald_layout_assign_addresses::{AddressInputs, AssignedAddresses, assign_addresses};
use bald_layout_assign_section_order::{OrderOptions, order_sections};
use bald_layout_assign_state::{Prepared, PreparedImage, PreparedLayout, PreparedScript, PreparedSymbols};
use bald_layout_bin_types::Bin;
use bald_layout_builtin_segments::insert_data_prefix;
use bald_layout_control::SeparateCode;
use bald_layout_dyn::DynShape;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{
    BASE_ADDR, Deletions, LldSegments, Paging, SegmentRules, ehdr_size, header_segment, phdr_size,
};
use bald_layout_script_bounds::{Bound, target_symbols};
use bald_layout_script_order::fed_sections;
use bald_layout_script_pass as script;
use bald_layout_script_state::ObjSym;
use bald_layout_script_types::{EhFrames, OutSecs};
use bald_layout_segments::{
    build_load_segments, has_phdr_header, has_property_header, has_tls_sections_in, validate_elf_program_header_count,
};
use bald_layout_types::{SectionLayout, SyntheticLayout};
use bald_layout_user_placement as user_placement;
use bald_resolve_types::Resolution;
use bald_script_early::with_dso_definitions;
use bald_script_empty_policy::Retention;
use bald_script_sections::Sections;
use rustc_hash::FxHashMap;
#[derive(Clone, Copy)]
pub struct SectionOptions<'a> {
    pub image: &'a bald_layout_options::ImageOptions<'a>,
    pub target: &'a bald_layout_options::TargetOptions,
    pub no_cross_refs: bool,
    pub early_defined: Option<&'a bald_script_early::SortedFacts>,
    pub gc_sections: bool,
    pub lld: bool,
    pub relro: bool,
    pub emit_relocs: bool,
    pub script: Option<&'a Sections>,
    pub orphan_diagnostics: bald_layout_orphan_diagnostics::Options,
    pub section_start: &'a [(String, u64)],
    pub now: bool,
}
/// What ordering output sections reads of `opts`.
fn order_options<'a>(opts: &SectionOptions<'a>, retention: Option<&'a Retention>) -> OrderOptions<'a> {
    OrderOptions {
        script: opts.script,
        control: opts.image.control,
        section_start: opts.section_start,
        orphan_diagnostics: opts.orphan_diagnostics,
        arch: opts.target.arch,
        magic: opts.image.magic,
        page_size: opts.target.page_size,
        lld: opts.lld,
        shared: opts.image.shared,
        headerless: opts.image.headerless,
        execute_only: opts.image.execute_only,
        now: opts.now,
        retention,
        commons: None,
    }
}
fn ordered_layout(
    opts: &SectionOptions<'_>,
    order: &[OutputSectionId],
    outsecs: &mut [OutputSection],
    (base, page, extra_phdrs): (u64, u64, u64),
    relro_enabled: bool,
    dynamic: bool,
) -> Result<user_placement::order::OrderedLayout> {
    let arch = opts.target.arch;
    user_placement::order::assign(
        &user_placement::order::OrderInputs {
            tokens: &opts.image.control.section_order,
            order,
            base,
            page,
            separate: opts.image.control.separate_code(),
            rosegment: opts.image.rosegment,
            execute_only: opts.image.execute_only,
            extra_phdrs,
            headers_size: &|phnum| ehdr_size(arch) + phnum * phdr_size(arch),
            relro: &|s| relro_enabled && bald_layout_builtin_segments::in_relro_for(s, opts.now, opts.lld),
            dynamic,
        },
        outsecs,
    )
}
fn ordered_addresses(
    ordered: user_placement::order::OrderedLayout,
    outsecs: &mut [OutputSection],
    order: &[OutputSectionId],
) -> Result<AssignedAddresses> {
    let mut off = ordered.off;
    bald_layout_unloaded::lay_out(outsecs, order, &mut off)?;
    let (relro_addr, relro_size) = ordered.relro.unwrap_or((0, 0));
    let relro_offset = outsecs
        .iter()
        .find(|s| s.flags & SHF_ALLOC != 0 && !s.is_nobits() && s.addr == relro_addr)
        .map_or(0, |s| s.offset.get());
    Ok(AssignedAddresses {
        headers_addr: ordered.headers_addr,
        adjusted_phnum: None,
        unused_phdrs: 0,
        order: None,
        segments: ordered.segments,
        vaddr: ordered.vaddr,
        file_data_end: off,
        block_bases: Default::default(),
        script: PreparedScript::default(),
        script_syms: ordered.symbols,
        script_sym_sections: FxHashMap::default(),
        relro_addr,
        relro_offset,
        relro_size,
    })
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn prepare<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    bin: Bin<'link>,
    shape: DynShape,
    opts: SectionOptions<'_>,
    (deletions, folded, folds): (&Deletions, &bald_folded_sections::FoldedSections, &[SectionFold]),
) -> Result<Prepared<'link>> {
    let arch = opts.target.arch;
    let (pie, relro, shared, page_size) = (opts.image.pie, opts.relro, opts.image.shared, opts.target.page_size);
    if opts.lld
        && arch.is_ppc64()
        && opts.script.is_some_and(|s| s.symbols().iter().any(|(name, provide, _)| !provide && *name == b".TOC."))
    {
        anyhow::bail!(".TOC. cannot be redefined by a linker script in ld.lld mode");
    }
    if bald_layout_script_flags::invalid_name_table(opts.script, opts.lld) {
        anyhow::bail!("discarding .shstrtab section is not allowed");
    }
    if bald_layout_script_flags::discards_needed_got(opts.script, !shape.got.entries.is_empty()) {
        anyhow::bail!("discarding .got section is not allowed: the link needs GOT entries");
    }
    let pic = pie || shared;
    let default_base = match arch {
        Arch::X86_64 | Arch::X32 | Arch::Aarch64 | Arch::Aarch64Be if opts.lld && opts.image.headerless => 0x20_0000,
        Arch::LoongArch64 if opts.lld => 0x1_0000,
        Arch::X86 if opts.lld => BASE_ADDR,
        Arch::X86_64 | Arch::X32 | Arch::Aarch64 | Arch::Aarch64Be if opts.lld => 0x20_0000,
        Arch::Riscv64 | Arch::Riscv64Be | Arch::Riscv32 | Arch::Riscv32Be => 0x1_0000,
        Arch::X86
        | Arch::Arm
        | Arch::ArmBe
        | Arch::LoongArch64
        | Arch::LoongArch32
        | Arch::Ppc64
        | Arch::Ppc64Be
        | Arch::Ppc64V1
        | Arch::S390x
        | Arch::Sparc64
        | Arch::Amdgpu
        | Arch::M68k
        | Arch::Ppc32 => arch.default_image_base(),
        Arch::X86_64 | Arch::X32 | Arch::Aarch64 | Arch::Sh4 | Arch::Aarch64Be | Arch::Sh4Be => BASE_ADDR,
    };
    let pic_base = pic
        && (opts.lld
            || opts.image.magic == Magic::Normal
            || opts.script.is_some_and(|script| script.insert().is_none()));
    // A default base below the maximum page size would round down to 0 (GNU ld PR 34184), if not -N or -n.
    let (page, least) = (page_size, if opts.image.magic == Magic::Normal { page_size } else { 0 });
    let base: u64 = opts.image.image_base.unwrap_or(if pic_base { 0 } else { default_base.max(least) });
    let mut requested_image_base = base;
    let Bin {
        mut outsecs,
        mut placements,
        placement_candidates,
        merge,
        merge_writes,
        many_merge_frags,
        common_offsets,
        common_sec,
        tls_common_sec,
        mut link_order_targets,
        mut class_spills,
        mut script_plans,
        script_aux,
        script_data,
        script_fills,
        has_eh_frame: _,
        arm_exidx_deletions: _,
        hosted,
        script_merge,
        metadata,
        stack_exec,
        link_warnings,
    } = bin;
    script::keep_empty_common(
        &mut script_plans,
        common_sec,
        !common_offsets.is_empty() && common_sec.is_some_and(|id| outsecs.secs[id].size == 0),
        opts.script,
    );
    bald_layout_default_queries::materialize(
        &mut outsecs,
        opts.script,
        arch,
        opts.image.shared,
        opts.image.headerless,
        opts.image.magic,
    );
    let OutSecs { secs: mut outsecs, mut by_name, .. } = outsecs;
    let patched = matches!(arch, Arch::X86_64 | Arch::Aarch64 | Arch::Riscv64) && !shape.got.short_reach;
    let reserve = opts.image.incremental.enabled() && opts.script.is_none() && patched;
    bald_layout_unloaded::protected_room(reserve, arch, shape.got.size, &mut outsecs);
    if !opts.lld
        && let Some(text) = bald_layout_script_flags::special_text(&outsecs)
    {
        outsecs[text.index()].flags &= !bald_elf_types::SHF_WRITE;
    }
    for &(suffix, section) in &resolution.start_stop_renamed {
        if let Some(&id) = by_name.get(section) {
            by_name.entry(suffix.into()).or_insert(id);
        }
    }
    let DynShape {
        mut got,
        iplt,
        abs64_sites,
        auth_data_sites,
        global_flags,
        dyn_info,
        ifunc_sections,
        eh,
        mut eh_sec,
        eh_hdr_sec,
        got_sec,
        ..
    } = shape;
    bald_layout_script_input_order::own::append_copy_storage(
        opts.lld && by_name.contains_key(b".dynbss".as_slice()),
        &mut outsecs,
        &mut script_plans,
        opts.script,
    );
    bald_layout_script_input_order::own::script_hosts(&mut outsecs, &mut script_plans, &mut eh_sec);
    let (emit_reloc_secs, mut named) = bald_layout_emit_relocs::plan_sections_with_pool(
        Some(par),
        (opts.emit_relocs, opts.lld),
        arch,
        files,
        &placements,
        &mut outsecs,
        (deletions, folded, (eh_sec, &eh)),
        &script_plans,
        // Without a script these inputs stay in their hosts. LLD keeps
        // every hosted section, including an empty one (drop_empty_sections).
        |section| opts.lld && opts.script.is_none() && section.inputs.any(),
    )?;
    user_placement::validate(
        opts.image.control,
        opts.script.is_some_and(|sc| sc.insert().is_none()),
        !opts.section_start.is_empty(),
        opts.image.magic != Magic::Normal,
    )?;
    if !opts.image.control.section_align.is_empty() {
        for osec in &mut outsecs {
            if let Some(align) = opts.image.control.section_align(&osec.name) {
                osec.align = align;
            }
        }
    }
    if script_plans.iter().any(|plan| plan.input_policy & (16 | 64) != 0) {
        let made = bald_layout_bin_script::linker_made(&outsecs);
        bald_layout_script_input_order::order(&mut script_plans, files, &made, &mut outsecs)?;
    }
    if opts.script.is_some()
        && (metadata.build_id.is_some()
            || metadata.package.is_some()
            || metadata.memtag.is_some()
            || metadata.gnu_property.is_some()
            || metadata.riscv_attributes.is_some())
    {
        let made = bald_layout_bin_script::linker_made(&outsecs);
        script::prepare_note_types(opts.script, &script_plans, &mut outsecs, &made, opts.image.magic == OMagic);
    }
    let input_types = if opts.script.is_some() && !opts.lld {
        bald_layout_script_order::unwind::input_types(
            &script_plans,
            &bald_layout_bin_script::linker_made(&outsecs),
            eh.input_type,
            files,
            &placements,
        )
    } else {
        Vec::new()
    };
    let input_writable = opts
        .script
        .filter(|sc| !opts.lld && sc.commands().iter().any(|c| c.output().is_some_and(|o| o.readonly)))
        .map_or_else(Vec::new, |sc| {
            bald_layout_script_order::inputs::readonly_writable(sc, files, &placements, &outsecs)
        });
    let handling = opts.orphan_diagnostics.handling;
    let unmatched = opts.script.filter(|sc| sc.insert().is_none()).map_or(0, |sc| {
        bald_layout_orphan_diagnostics::report_unmatched_inputs(diagnostics, sc, files, &placements, handling)
    });
    let retention = bald_layout_script_imports::lld_retention(opts.script, resolution, opts.early_defined);
    let (mut order, script_anchors, restore_tls_align) = order_sections(
        diagnostics,
        &mut outsecs,
        &placements,
        &merge,
        &OrderOptions { commons: common_sec, ..order_options(&opts, retention.as_ref()) },
        &input_types,
        &input_writable,
    )?;
    bald_layout_orphan_diagnostics::unmatched_inputs_error(diagnostics, handling, unmatched)?;
    if !opts.lld && opts.image.magic == Magic::OMagic {
        for output in &mut outsecs {
            if output.name.as_ref() == b".text" {
                output.flags |= SHF_WRITE;
            }
        }
    }
    if opts.lld
        && opts.image.headerless
        && opts.script.is_none()
        && opts.section_start.iter().any(|(name, _)| name == ".text")
        && let Some(note) = metadata.build_id.as_ref()
        && let Some(text) = order.iter().position(|id| outsecs[*id].name.as_ref() == b".text")
        && let Some(at) = order.iter().position(|id| *id == note.section)
    {
        let section = order.remove(at);
        let text = if at < text { text - 1 } else { text };
        order.insert(text + 1, section);
    }
    let mbind_phdrs = bald_layout_mbind::prepare(
        &mut outsecs,
        !opts.lld
            && opts.image.magic == bald_args_elf::Magic::Normal
            && opts.script.is_none_or(|script| script.phdrs().is_empty()),
        opts.target.common_page_size,
    );
    let has_tls = has_tls_sections_in(&outsecs, opts.lld);
    let replacing_script = opts.script.filter(|sc| bald_layout_script_order::owns_addresses(sc, &outsecs));
    let lld_relro = (replacing_script.filter(|_| opts.lld))
        .filter(|sc| relro && !sc.default_precedes && sc.phdrs().is_empty())
        .map(|_| opts.now);
    let relro_enabled = relro
        && match replacing_script {
            Some(sc) if !sc.default_precedes => sc.makes_relro() || lld_relro.is_some(),
            _ => dyn_info.is_some() || !opts.image.headerless,
        };
    let anchored = (opts.script, script_anchors.as_slice());
    let note_groups = bald_layout_note_groups::note_groups(&outsecs, &order, anchored, opts.section_start);
    let note_runs: Vec<_> =
        (note_groups.iter()).map(|&(first, last, align)| (order[first], order[last], align)).collect();
    let relro_phdr = !opts.image.headerless
        && relro_enabled
        && (replacing_script.is_some()
            || bald_layout_builtin_segments::has_relro(&outsecs, &order, opts.now, (opts.lld, opts.script, arch)));
    let interp_phdr = bald_layout_script_phdr_members::interpreter_section(
        &outsecs,
        &by_name,
        &script_plans,
        dyn_info.as_ref().and_then(|d| d.layout.interp_phdr),
    )
    .filter(|_| !opts.lld || !(opts.image.headerless || opts.image.magic == bald_args_elf::Magic::NMagic));
    let phdr = has_phdr_header(interp_phdr.is_some(), opts.lld, opts.image.magic, opts.image.headerless);
    let attribute_phdrs = script::attribute_phdrs(&outsecs, arch);
    let fixed_extra_phdrs = mbind_phdrs
        + opts.image.gnu_stack.is_some() as u64
        + opts.image.s390_pgste as u64
        + opts.image.openbsd_nobtcfi as u64
        + opts.image.openbsd_wxneeded as u64
        + attribute_phdrs
        + has_tls as u64
        + eh_hdr_sec.is_some() as u64
        + note_groups.len() as u64
        + has_property_header(&outsecs, &order, metadata.gnu_property.is_some()) as u64
        + metadata.sframe.is_some() as u64
        + relro_phdr as u64
        + (arch.is_arm() && bald_arm_exidx::segment(&outsecs).is_some()) as u64
        + dyn_info.as_ref().is_some_and(|d| outsecs[d.layout.dynamic_sec].size > 0) as u64
        + interp_phdr.is_some() as u64
        + phdr as u64;
    let mut extra_phdrs =
        opts.image.spare_program_headers.checked_add(fixed_extra_phdrs).context("program-header count overflows")?;
    validate_elf_program_header_count(extra_phdrs)?;
    let mut script_objsyms =
        bald_script_object_values::object_symbols(opts.script, resolution, files, &placements, &merge, &script_merge);
    // An object's reference makes the linker define `__start_SEC`, which
    // DEFINED then sees; a DEFINED-only read does not.
    for &id in opts.script.map_or(&[][..], |_| &resolution.start_stop_defined) {
        let name = resolution.globals[id.index()].name();
        if let Some(&section) = bald_resolve_types::start_stop_target(name).and_then(|target| by_name.get(target)) {
            let bound = if name.starts_with(b"__start_") { Bound::Start(section) } else { Bound::Stop(section) };
            script_objsyms.entry(name.to_vec()).or_insert(ObjSym::Bound(bound, true));
        }
    }
    for (name, bound) in target_symbols(&outsecs, base, opts.script, arch, (has_tls, dyn_info.is_some(), shared, pic)) {
        script_objsyms.entry(name).or_insert(ObjSym::Bound(bound, false));
    }
    for symbol in script_objsyms.values_mut() {
        if let ObjSym::Sec { input, val, off, .. } = symbol {
            // The script moves the copy ICF kept, not the folded one.
            if folded.contains(input)
                && let Some(fold) = folds.iter().find(|fold| fold.removed() == *input)
            {
                *input = fold.representative();
            }
            let relaxed = deletions.remap(*input, (*val).into()).get();
            *off = off.wrapping_sub(*val).wrapping_add(relaxed);
            *val = relaxed;
        }
    }
    if let Some(dynamic) = &dyn_info {
        let readonly_storage = (opts.script.is_some() && dynamic.metadata.copies.iter().any(|copy| copy.readonly))
            .then(|| {
                outsecs
                    .iter()
                    .position(|section| section.name.as_ref() == b".data.rel.ro" && section.backend_metadata.produced())
                    .map(OutputSectionId::from_usize_unchecked)
            })
            .flatten();
        let section = |name: &[u8]| {
            if name == b".data.rel.ro" {
                readonly_storage.or_else(|| by_name.get(name).copied())
            } else {
                by_name.get(name).copied()
            }
        };
        bald_layout_script_imports::add(opts.script, resolution, dynamic, section, &mut script_objsyms);
    }
    let completed = dyn_info
        .as_ref()
        .and_then(|info| with_dso_definitions(opts.early_defined, &info.metadata.script_dso_definitions));
    let early_defined = completed.as_ref().or(opts.early_defined);
    if opts.script.is_some() && (got_sec.is_some() || dyn_info.is_some()) {
        let got_base = if arch.is_x86_family() {
            dyn_info
                .as_ref()
                .and_then(|dynamic| dynamic.layout.plt.entries().map(|plt| plt.got).or(dynamic.layout.plt.reserved()))
                .or_else(|| by_name.get(b".got.plt".as_slice()).copied())
                .or(got_sec)
        } else {
            got_sec
        };
        bald_layout_script_imports::add_backend_symbols(
            resolution,
            (got_base, got.ppc32_base),
            dyn_info.as_ref().map(|dynamic| dynamic.layout.dynamic_sec),
            got_sec.filter(|_| arch.is_ppc64()).and_then(|got| {
                let toc_output = by_name.contains_key(b".toc".as_slice());
                bald_layout_script_imports::toc_symbol(resolution, got, (opts.lld, toc_output))
            }),
            &mut script_objsyms,
        );
    }
    bald_script_object_values::add_common_symbols(
        opts.script,
        resolution,
        common_sec,
        &common_offsets,
        &mut script_objsyms,
    );
    let mut link_order_relinked = false;
    let (script_plan, script_objsyms) = match replacing_script {
        Some(sc) => {
            let default_snapshot = if sc.default_precedes && sc.regions().is_empty() {
                Some((
                    diagnostics,
                    bald_layout_builtin_reuse::SnapshotOptions {
                        gnu_insert: sc.inserts.iter().any(|insert| insert.anchor().is_some()).then_some(sc),
                        minimum_headers: 0,
                        lld: opts.lld,
                        arch,
                        base,
                        page,
                        extra_phdrs,
                        relro_phdr,
                        control: opts.image.control,
                        section_start: opts.section_start,
                        magic: opts.image.magic,
                        rosegment: opts.image.rosegment,
                        execute_only: opts.image.execute_only,
                        now: opts.now,
                        headerless: opts.image.headerless,
                        relro: opts.relro,
                        dynamic: dyn_info.is_some(),
                    },
                ))
            } else {
                None
            };
            let assigned = script::assign_refined(
                par,
                script::AssignInputs {
                    check_sections: opts.image.check_sections,
                    early_defined,
                    default_snapshot,
                    lld: opts.lld,
                    sections: sc,
                    order: &order,
                    script_dots: script_aux.dots(),
                    object_symbols: script_objsyms,
                    provided_symbols: &bald_layout_script_imports::provided(sc, resolution, early_defined),
                    base: if opts.lld && !sc.default_precedes { opts.image.image_base.unwrap_or(0) } else { base },
                    page,
                    segments: SegmentRules {
                        separate_code: (opts.image.control).script_separate_code(arch),
                        lld: LldSegments::when(opts.lld, opts.image.rosegment, lld_relro)
                            .map(|s| s.with_xosegment(opts.image.control.xosegment)),
                        paging: Paging::of(opts.image.magic == NMagic, opts.image.magic == OMagic),
                    },
                    headerless: opts.image.headerless,
                    load_headers: bald_layout_script_imports::reads_headers(sc, resolution, &outsecs, early_defined)
                        || interp_phdr.is_some(),
                    relro_phdr,
                },
                &mut outsecs,
                &mut script_plans,
                &script_anchors,
                &mut placements,
                extra_phdrs,
                arch,
                (files, opts.target.arm.merge_exidx, deletions),
                &mut class_spills,
            )?;
            for message in &assigned.warnings {
                diagnostics.warn(format_args!("{message}"));
            }
            extra_phdrs = extra_phdrs - attribute_phdrs + script::attribute_phdrs(&outsecs, arch)
                - u64::from(relro_phdr && assigned.plan.relro.is_none());
            link_order_relinked = assigned.link_order_targets.is_some();
            link_order_targets = assigned.link_order_targets.unwrap_or(link_order_targets);
            let mut plan = assigned.plan;
            let slot = phdr && (opts.lld || interp_phdr.is_none()) && plan.phdrs.is_none();
            let headers = (ehdr_size(arch), plan.headers_size);
            let unmapped = slot && header_segment(&plan.segments, headers.0, headers.1).is_none();
            plan.phnum -= u64::from(unmapped);
            extra_phdrs -= u64::from(unmapped);
            (Some(plan), assigned.object_symbols)
        }
        None => (None, script_objsyms),
    };
    let ordered = if opts.image.control.section_order.is_empty() {
        None
    } else {
        Some(ordered_layout(&opts, &order, &mut outsecs, (base, page, extra_phdrs), relro_enabled, dyn_info.is_some())?)
    };
    let gnu_insert = opts.script.filter(|script| !opts.lld && !script.default_precedes && script.insert().is_some());
    // To LLD only a SECTIONS command replaces the default layout.
    let scriptless = opts.script.is_none_or(|script| script.default_precedes) || opts.lld && script_plan.is_none();
    let (segments, one_segment) = match ordered {
        Some(_) => (Vec::new(), opts.image.magic != Magic::Normal),
        None => build_load_segments(
            diagnostics,
            &outsecs,
            &order,
            (opts.image.magic, arch, opts.image.headerless),
            opts.image.rosegment,
            page,
            opts.section_start,
            (false, opts.lld, opts.image.control.xosegment),
            (script_plan.is_some(), gnu_insert, scriptless, base),
        ),
    };
    if relro_phdr
        && opts.image.magic == Magic::Normal
        && gnu_insert.is_some_and(|script| insert_data_prefix(script, &outsecs, &order, &segments, arch))
    {
        extra_phdrs -= 1;
    }
    let phdr_counted = script_plan.is_none();
    let (headers_apart, phnum) = match (&script_plan, &ordered) {
        (Some(p), _) => (false, p.phnum),
        (None, Some(o)) => (false, o.phnum),
        (None, None) => {
            let (apart, loads) = bald_layout_builtin_reuse::load_headers(
                &segments,
                &outsecs,
                &order,
                (opts.section_start, opts.image.control, opts.image.rosegment, scriptless),
                (arch, opts.image.magic, opts.image.headerless, opts.lld),
                base,
                page,
            );
            (apart, loads + extra_phdrs + u64::from(apart))
        }
    };
    let spare_program_headers = if let Some(plan) = &script_plan {
        plan.spare_phdrs(extra_phdrs - opts.image.spare_program_headers)
    } else {
        opts.image.spare_program_headers + ordered.as_ref().map_or(0, |o| o.unused_phdrs)
    };
    validate_elf_program_header_count(phnum)?;
    let headers_size = match &script_plan {
        Some(p) => p.headers_size,
        None => ehdr_size(arch) + phnum * phdr_size(arch),
    };
    if opts.lld
        && opts.image.image_base.is_none()
        && !pic_base
        && script_plan.is_none()
        && !opts.image.headerless
        && opts.image.control.section_order.is_empty()
        && let Some(lowered) =
            user_placement::lld_placed_base(&outsecs, &order, opts.section_start, (base, page, headers_size))
    {
        requested_image_base = lowered;
    }
    let base = requested_image_base;
    let implicit_execute_only = opts.image.execute_only && ordered.is_none();
    let AssignedAddresses {
        headers_addr,
        adjusted_phnum,
        unused_phdrs,
        order: reordered,
        mut segments,
        vaddr,
        file_data_end,
        block_bases,
        mut script,
        mut script_syms,
        script_sym_sections,
        relro_addr,
        relro_offset,
        relro_size,
    } = match ordered {
        Some(ordered) => ordered_addresses(ordered, &mut outsecs, &order)?,
        None => assign_addresses(
            AddressInputs {
                diagnostics,
                rosegment: opts.image.rosegment,
                execute_only: opts.image.execute_only,
                script: opts.script,
                early_defined,
                section_start: opts.section_start,
                control: opts.image.control,
                magic: opts.image.magic,
                now: opts.now,
                resolution,
                order: &order,
                script_dots: script_aux.dots(),
                script_plans: &script_plans,
                script_objsyms: &script_objsyms,
                base,
                page,
                common_page: opts.target.common_page_size,
                headers_size,
                headerless: opts.image.headerless,
                arch,
                separate: match (opts.image.headerless, opts.image.control.separate_code) {
                    (_, None)
                        if !opts.lld
                            && !opts.image.execute_only
                            && opts.script.is_some_and(|s| s.default_precedes)
                            && arch.is_x86_family() =>
                    {
                        SeparateCode::Code
                    }
                    (true, None) if arch.is_x86_family() => SeparateCode::Code,
                    (true, None) => SeparateCode::Off,
                    _ => opts.image.control.builtin_separate_code(arch, opts.image.execute_only),
                },
                headers_apart,
                ld_relro: opts.image.headerless
                    && !opts.lld
                    && opts.relro
                    && bald_layout_builtin_reuse::has_ld_relro(&outsecs, opts.now),
                relro_enabled,
                join_loads: !opts.image.incremental.enabled(),
            },
            &mut outsecs,
            &mut placements,
            segments,
            script_plan,
            script_data,
            script_fills,
        )?,
    };
    // A script's body, replayed at its section's address, places afresh the
    // inputs it lays out; the ones ICF folded follow the copies kept.
    if opts.script.is_some() {
        bald_layout_placement::apply_folds(par, &mut placements, folds);
    }
    order = reordered.unwrap_or(order);
    if let Some((first, alignment)) = restore_tls_align {
        outsecs[first].align = alignment;
    }
    let spare_program_headers = spare_program_headers + unused_phdrs;
    let headers_size = adjusted_phnum.map_or(headers_size, |count| ehdr_size(arch) + count * phdr_size(arch));
    if implicit_execute_only && script.script_phdrs.is_none() {
        bald_layout_segments::execute_only(&mut segments, headers_size);
    }
    let phnum = adjusted_phnum.unwrap_or(phnum);
    validate_elf_program_header_count(phnum)?;
    let slack = opts.image.incremental.enabled() && opts.script.is_none();
    let file_data_end = bald_layout_unloaded::add_room(slack, reserve, &mut outsecs, &order, file_data_end);
    if let Some(told) = opts.image.data_end {
        told(file_data_end);
    }
    bald_layout_script_phdr::refresh_nonallocated(arch, opts.script, &outsecs, &order, script.script_phdrs.as_mut())?;
    let phnum = phnum
        - bald_layout_script_phdr::drop_memberless_loads(opts.script, &outsecs, &order, script.script_phdrs.as_mut())?;
    let base = headers_addr.unwrap_or(base);
    if !opts.lld && opts.script.is_none() && requested_image_base != base {
        script_syms.insert(b"__executable_start".to_vec(), requested_image_base);
    }
    let unmapped_phdr = script.script_phdrs.is_none()
        && phdr_counted
        && phdr
        && (interp_phdr.is_none() || opts.lld && opts.script.is_some())
        && header_segment(&segments, ehdr_size(arch), headers_size).is_none();
    let (phdr, phnum) = (phdr && !unmapped_phdr, phnum - u64::from(unmapped_phdr));
    if let Some(physical) = opts.image.control.physical_image_base {
        user_placement::apply_physical_image_base(physical, page, &mut segments, &mut outsecs);
    }
    let raw = opts.image.headerless && !opts.lld;
    let overlap = bald_layout_section_overlap::check_sections(
        diagnostics,
        &mut outsecs,
        &order,
        (opts.image.check_sections, arch),
        (opts.lld, opts.image.gold, raw),
        opts.script,
    )?;
    script.overlap = script.overlap.or(overlap);
    if arch.is_32bit()
        && let Some(sections) = opts.script
    {
        for segment in &mut segments {
            segment.paddr &= u64::from(u32::MAX);
            if !sections.lld {
                segment.vaddr &= u64::from(u32::MAX);
            }
        }
        for header in script.script_phdrs.iter_mut().flatten() {
            header.p_paddr &= u64::from(u32::MAX);
            if !sections.lld {
                header.p_vaddr &= u64::from(u32::MAX);
            }
        }
    }
    if !opts.lld && !opts.image.headerless && script.script_phdrs.is_none() {
        bald_layout_segments::validate_tls_adjacent_in(&outsecs, &order, opts.script.is_some(), opts.script)?;
    }
    if !opts.image.headerless && script.script_phdrs.is_none() {
        validate_tls_nobits_after_data(&outsecs, &order)?;
    }
    if opts.lld
        && opts.script.is_none_or(|script| script.insert().is_some())
        && let Err(error) = bald_elf_section_contracts::validate_image_base(&outsecs, &order, requested_image_base)
    {
        bald_elf_error_policy::report(opts.image.noinhibit_exec.then_some(diagnostics), true, error)?;
    }
    let got_addr = got_sec
        .map(|section| {
            let prefix =
                block_bases.linker_contents.iter().find(|(id, _, _)| *id == section).map_or(0, |(_, start, _)| *start);
            outsecs[section].addr + prefix
        })
        .unwrap_or(0);
    if let Some(plan) =
        dyn_info.as_ref().and_then(|info| info.layout.tlsdesc.as_deref()).filter(|plan| plan.lazy.is_some())
    {
        bald_tlsdesc::rebase(std::sync::Arc::make_mut(&mut got), plan, &outsecs, got_addr);
    }
    let got_base = if arch.is_x86_family() || arch.is_sh4() {
        dyn_info
            .as_ref()
            .and_then(|d| d.layout.plt.entries().map(|plt| plt.got).or(d.layout.plt.reserved()))
            .or_else(|| by_name.get(b".got.plt".as_slice()).copied())
            .map(|section| outsecs[section].addr)
            .unwrap_or(got_addr)
    } else {
        got_addr + got.ppc32_base
    };
    let iplt_addr =
        ifunc_sections.map(|sections| outsecs[sections.iplt].addr | u64::from(metadata.arm_thumb(arch))).unwrap_or(0);
    let igot_addr = ifunc_sections.map(|sections| outsecs[sections.igot].addr).unwrap_or(0);
    let rela_iplt_bounds = ifunc_sections
        .and_then(|sections| sections.rela_iplt)
        .map_or((0, 0), |section| (outsecs[section].addr, outsecs[section].addr + outsecs[section].size));
    let mut tls_members = Vec::new();
    if let Some(sc) = opts.script.filter(|sc| opts.lld && sc.phdrs().iter().any(|p| p.p_type == PT_TLS)) {
        let members =
            bald_layout_script_phdr_members::phdr_members_with_anchors(sc, &outsecs, &order, &script_anchors)?;
        tls_members.extend(sc.phdrs().iter().zip(members).filter(|(p, _)| p.p_type == PT_TLS).flat_map(|(_, m)| m));
    }
    let (tls, tp_addr) = bald_layout_segments::tls_layout_in(&outsecs, arch, page, (opts.lld, &tls_members));
    let mut tls = tls.filter(|_| has_tls);
    if opts.lld
        && opts.script.is_some()
        && let Some(tls) = &mut tls
        && let Some(&last) = order.iter().rfind(|&&section| outsecs[section].flags & SHF_TLS != 0)
    {
        tls.filesz =
            bald_layout_segments::tls_file_size(&outsecs, &order, last, tls.vaddr, tls.vaddr + tls.memsz, tls.offset);
    }
    if let Some(dynamic) = dyn_info.as_ref().filter(|d| !d.metadata.copies.is_empty()) {
        for name in [b".bss".as_slice(), b".data.rel.ro".as_slice()] {
            if let Some(&id) = by_name.get(name)
                && outsecs[id].size == 0
                && dynamic.metadata.copies.iter().any(|copy| copy.readonly == (name == b".data.rel.ro"))
            {
                named.resize(outsecs.len(), false);
                named[id.index()] = true;
            }
        }
    }
    // An `.eh_frame` without records stays only for code that names a place in it.
    if let Some(eh) = eh_sec.filter(|&eh| outsecs[eh].size == 0)
        && bald_layout_unwind::referenced(files, &placements)?
    {
        named.resize(outsecs.len(), false);
        named[eh.index()] = true;
    }
    let numbered = order.clone();
    bald_layout_segments::drop_empty_sections(
        &outsecs,
        &mut order,
        opts.script,
        &named,
        opts.lld,
        |name| resolution.active_provide(name),
        || {
            (
                fed_sections(&outsecs, &placements),
                script::kept_backend_inputs(&outsecs, arch, opts.script, &script_plans),
            )
        },
    );
    bald_layout_segment_numbers::renumber_segments(&mut segments, &numbered, &order);
    let position = |id| order.iter().position(|&o| o == id);
    if arch.is_arm() {
        script.arm_exidx_spans = bald_arm_exidx::spans(files, &placements, &script_plans);
    }
    let note_groups: Vec<_> = (note_runs.into_iter())
        .filter_map(|(first, last, align)| Some((position(first)?, position(last)?, align)))
        .collect();
    Ok(Prepared {
        layout: PreparedLayout {
            sections: SectionLayout {
                debug_twins: Default::default(),
                arm_states: Default::default(),
                icf_folded: Default::default(),
                common_sec,
                outsecs,
                placements,
                placement_candidates,
                merge,
                merge_writes,
                many_merge_frags,
                link_order_targets,
                link_order_relinked,
                class_spills: class_spills.made,
                link_warnings,
                order,
                linker_contents: hosted
                    .iter()
                    .filter(|inputs| inputs.contents != 0)
                    .map(|inputs| (inputs.section, 0, inputs.contents))
                    .chain(block_bases.linker_contents.iter().copied())
                    .collect(),
            },
            metadata,
            abs64_sites,
            auth_data_sites,
            global_flags,
            dyn_info,
            synthetic: SyntheticLayout {
                // Final symbol values supply these addresses in finish.
                ppc64_toc: 0,
                ppc64_tocs: None,
                ppc64_save_restore: None,
                got_addr_off_global: Vec::new(),
                iplt_resolvers: Vec::new(),
                gp_addr: None,
                got,
                iplt,
                ifunc_sections,
                eh: EhFrames { base: block_bases.eh_frame, ..eh },
                eh_sec,
                eh_hdr_sec,
                interp_phdr,
                got_sec,
                got_addr,
                got_base,
                iplt_addr,
                igot_addr,
                tls,
                tp_addr,
            },
            image: PreparedImage {
                base,
                page,
                note_groups,
                one_segment,
                phdr,
                phnum,
                spare_program_headers,
                segments,
                file_data_end,
                relro_addr,
                relro_offset,
                // Headerless output plans no PT_GNU_RELRO, so it emits none.
                relro_size: if relro_phdr { relro_size } else { 0 },
                stack_exec,
                filler: opts.image.control.filler,
                incremental: opts.image.incremental,
            },
            script,
        },
        symbols: PreparedSymbols {
            by_name,
            common_offsets,
            common_sec,
            tls_common_sec,
            block_bases,
            vaddr,
            script_syms,
            script_sym_sections,
            rela_iplt_bounds,
        },
        emit_reloc_secs,
    })
}

/// ld.lld places thread-local sections where a script or `--section-start`
/// puts them, but PT_TLS's file image runs up to its last initialized
/// section: a `.tbss` below that is initialized from the file's bytes at
/// its place instead of zeros, in every thread. Refuse it.
fn validate_tls_nobits_after_data(outsecs: &[OutputSection], order: &[OutputSectionId]) -> Result<()> {
    let tls = || {
        order
            .iter()
            .map(|section| &outsecs[*section])
            .filter(|s| s.flags & SHF_ALLOC != 0 && s.flags & SHF_TLS != 0 && s.size != 0)
    };
    let Some(data) = tls().filter(|s| !s.is_nobits()).max_by_key(|s| s.addr + s.size) else {
        return Ok(());
    };
    if let Some(bss) = tls().find(|s| s.is_nobits() && s.addr < data.addr + data.size) {
        return Err(bald_error::invalid_invocation(format!(
            "TLS sections are not adjacent: NOBITS section {} lies below the initialized TLS data of {}",
            String::from_utf8_lossy(&bss.name),
            String::from_utf8_lossy(&data.name)
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tls_nobits_tests {
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
    use bald_layout_merge_types::OutputSectionId;
    use bald_test_support_output_section::section;

    #[test]
    fn ld_lld_refuses_only_tbss_inside_the_initialized_image() {
        let tls = SHF_ALLOC | SHF_WRITE | SHF_TLS;
        let check = |sections: &[(&[u8], u64, u32, u64)]| {
            let sections: Vec<_> =
                (sections.iter()).map(|&(name, flags, ty, addr)| section(name, flags, ty, 16, 1, addr)).collect();
            let order: Vec<_> = (0..sections.len()).map(OutputSectionId::from_usize_unchecked).collect();
            super::validate_tls_nobits_after_data(&sections, &order).map_err(|e| format!("{e:#}"))
        };
        let data = SHF_ALLOC | SHF_WRITE;
        // Initialized data between TLS sections is only copied into each block.
        assert_eq!(
            check(&[
                (b".tdata", tls, SHT_PROGBITS, 0x1000),
                (b".gap", data, SHT_PROGBITS, 0x1010),
                (b".tdata2", tls, SHT_PROGBITS, 0x1020),
                (b".tbss", tls, SHT_NOBITS, 0x1030),
            ]),
            Ok(())
        );
        assert_eq!(check(&[(b".tdata", tls, SHT_PROGBITS, 0x1000), (b".tbss", tls, SHT_NOBITS, 0x9000)]), Ok(()));
        // `--section-start=.tbss=` below `.tdata`: its zeros come from the file.
        assert_eq!(
            check(&[
                (b".tbss", tls, SHT_NOBITS, 0x1000),
                (b".data", data, SHT_PROGBITS, 0x1010),
                (b".tdata", tls, SHT_PROGBITS, 0x3000),
            ]),
            Err("TLS sections are not adjacent: NOBITS section .tbss lies below the initialized TLS data of .tdata"
                .into())
        );
    }
}
