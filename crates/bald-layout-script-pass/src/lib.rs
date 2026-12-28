mod relro;
use anyhow::{Context, Result};
use bald_elf_types::{Arch, SHF_ALLOC};
use bald_layout_bin_script::apply_backend_inputs;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Placement, ehdr_size, phdr_size};
use bald_layout_script_empty::EmptySections;
use bald_layout_script_imports::linker_bounds;
use bald_layout_script_order::Plan;
use bald_layout_script_phdr::{DeclaredPhdrInputs, apply_at_padding, declared_phdrs, phdr_count};
use bald_layout_script_phdr_members::reserve::{HeaderRoom, Made};
use bald_layout_script_replay::replay_script_section;
use bald_layout_script_replay::validation::{self, backend};
use bald_layout_script_state::{
    ObjSym, PassInputs, PassResult, RelroBounds, Replayed, ScriptLayoutInputs, ScriptSymbols, refresh_common_symbols,
    refresh_objsyms,
};
use bald_layout_script_types::{ScriptDot, ScriptItem, ScriptSecPlan, update_attribute_flags};
use bald_script_claim::Claim;
use bald_script_class_spill::{budget, relink, spill};
use bald_script_class_spill_types::ClassSpills;
use bald_script_expr::AssignId;
use bald_script_expr::eval::SymbolSection;
use bald_script_sections::Sections;
use bald_script_symbol_types::snapshots::SectionSnapshot;
use rustc_hash::{FxHashMap, FxHashSet};
pub fn branch_expressions(arch: Arch) -> bool {
    matches!(arch, Arch::Riscv32 | Arch::Riscv32Be | Arch::Ppc32)
}
/// What a round leaves for the next one to repeat.
struct SettledState {
    segment_count: usize,
    sections: Vec<(u64, u64)>,
    symbols: FxHashMap<Vec<u8>, u64>,
    symbol_sections: FxHashMap<Vec<u8>, SymbolSection>,
    common_block: Option<(bald_layout_merge_types::OutputSectionId, u64)>,
    relro: Option<bald_script_relro_types::RelroAdjustment>,
    counters: Vec<u64>,
}
pub struct AssignInputs<'a> {
    pub check_sections: bool,
    pub early_defined: Option<&'a bald_script_early::SortedFacts>,
    pub sections: &'a Sections,
    pub order: &'a [OutputSectionId],
    pub script_dots: &'a [ScriptDot],
    pub object_symbols: FxHashMap<Vec<u8>, ObjSym>,
    pub provided_symbols: &'a rustc_hash::FxHashSet<bald_script_expr::AssignId>,
    pub base: u64,
    pub page: u64,
    pub segments: bald_layout_placement::SegmentRules,
    pub headerless: bool,
    pub load_headers: bool,
    pub lld: bool,
    pub relro_phdr: bool,
    pub default_snapshot:
        Option<(&'a bald_args_diagnostics::Diagnostics, bald_layout_builtin_reuse::SnapshotOptions<'a>)>,
}
fn dot_offsets(script_dots: &[ScriptDot]) -> FxHashMap<AssignId, u64> {
    script_dots.iter().map(|dot| (dot.assignment, dot.offset)).collect()
}
#[expect(clippy::too_many_arguments)]
pub fn assign_refined(
    par: &bald_par::Par,
    mut inputs: AssignInputs<'_>,
    outsecs: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    anchors: &[i64],
    placements: &mut [&mut [Placement]],
    extras: u64,
    arch: bald_elf_types::Arch,
    (files, merge, deletions): (&[bald_input_types::FileRef], bool, &bald_layout_placement::Deletions),
    class_spills: &mut ClassSpills,
) -> Result<Assigned> {
    if inputs.lld && inputs.sections.classes.is_some() {
        let mut spills = budget(inputs.sections, plans);
        // Measure injected tails against binning's sizes, not a walk's.
        let geometry = prepare_replay(
            (arch, inputs.segments.paging == bald_layout_placement::Paging::OMagic),
            inputs.sections,
            outsecs,
            plans,
            placements,
        )?;
        let mut relinked = None;
        // Spills that binning repeated moved linked sections before this walk.
        let known = class_spills.made.len();
        let mut relink_due = known != 0 && !bald_layout_bin_ordering::link_order_inputs(files).is_empty();
        loop {
            let assigned = assign(
                AssignInputs { object_symbols: std::mem::take(&mut inputs.object_symbols), ..inputs },
                outsecs,
                plans,
                anchors,
                placements,
                extras,
                arch,
            )?;
            let regions = &assigned.plan.regions;
            let fits = regions.iter().all(|r| r.used <= r.length);
            let moved = !fits
                && spills != 0
                && spill(inputs.sections, regions, outsecs, plans, placements, &mut class_spills.made);
            if !moved && !relink_due {
                let draft = class_spills.stubs && class_spills.made.len() > known;
                if !draft && (!fits || !arch.relaxes_code()) {
                    bald_layout_script_regions::check_spent(regions)?;
                }
                return Ok(Assigned { link_order_targets: relinked, ..assigned });
            }
            relink_due = false;
            spills = spills.saturating_sub(1);
            relinked = relink(par, (files, deletions), inputs.order, outsecs, plans, placements)?.or(relinked);
            for plan in plans.iter() {
                outsecs[plan.out_sec].size = replay_script_section(plan, 0, &geometry.linker_made, placements, None)?
                    .size
                    + geometry.injected_tails[plan.out_sec.index()];
            }
            inputs.object_symbols = assigned.object_symbols;
        }
    }
    if !arch.is_arm() {
        return assign(inputs, outsecs, plans, anchors, placements, extras, arch);
    }
    let sizes = |outsecs: &[OutputSection]| outsecs.iter().map(|section| section.size).collect::<Vec<_>>();
    let binned = sizes(outsecs);
    let assigned = assign(
        AssignInputs { object_symbols: std::mem::take(&mut inputs.object_symbols), ..inputs },
        outsecs,
        plans,
        anchors,
        placements,
        extras,
        arch,
    )?;
    let walked = sizes(outsecs);
    let policy = ((merge, inputs.lld), class_spills.stubs, deletions);
    if !bald_arm_exidx::refine(par, files, placements, outsecs, plans, policy) {
        return Ok(assigned);
    }
    // Another walk starts from binning's sizes: what a script adds to a section
    // (`. = ALIGN(256)`) would pass for a tail the linker injected, and count twice.
    for ((section, binned), walked) in outsecs.iter_mut().zip(binned).zip(walked) {
        section.size = section.size.wrapping_sub(walked).wrapping_add(binned);
    }
    inputs.object_symbols = assigned.object_symbols;
    assign(inputs, outsecs, plans, anchors, placements, extras, arch)
}
fn check_assertions(failures: &[Vec<u8>]) -> Result<()> {
    match failures.first() {
        Some(msg) => Err(bald_error::settled_layout("linker script assertion failed: ", msg)),
        None => Ok(()),
    }
}
/// GNU ld refuses a script that discards a table the dynamic output needs.
pub fn check_discarded_plt(sc: &Sections, outsecs: &[OutputSection]) -> Result<()> {
    let dynstr = !sc.lld && sc.claim_linker_made(b".dynstr") != Some(bald_script_sections::Place::Discard);
    let required_table = |section: &&OutputSection| {
        !sc.lld
            && section.backend_metadata.produced()
            && (dynstr && matches!(section.name.as_ref(), b".dynsym" | b".hash" | b".gnu.hash")
                || matches!(section.name.as_ref(), b".gnu.version" | b".gnu.version_d" | b".gnu.version_r"))
    };
    let discarded = |o: &&OutputSection| {
        (required_table(o)
            || o.size > 0
                && (matches!(o.name.as_ref(), b".plt" | b".iplt" | b".glink" | b".text.iplt")
                    || !sc.lld && o.name.as_ref() == b".got.plt"
                    // IFUNC slots, the IBT PLT and COPY storage the image still needs.
                    || o.backend_metadata.produced()
                        && matches!(o.name.as_ref(), b".igot" | b".igot.plt" | b".plt.sec" | b".dynbss" | b".data.rel.ro")))
            && sc.claim_linker_made(&o.name) == Some(bald_script_sections::Place::Discard)
    };
    match outsecs.iter().find(discarded) {
        Some(section) if required_table(&section) => Err(bald_error::invalid_invocation(format!(
            "could not find section {}",
            String::from_utf8_lossy(&section.name)
        ))),
        Some(o) => Err(bald_error::invalid_invocation(format!(
            "discarded output section: `{}'",
            String::from_utf8_lossy(&o.name)
        ))),
        None => Ok(()),
    }
}

pub struct Assigned {
    pub warnings: Vec<String>,
    pub plan: Plan,
    pub object_symbols: FxHashMap<Vec<u8>, ObjSym>,
    /// SHF_LINK_ORDER links sorted again after a CLASS spill.
    pub link_order_targets: Option<Vec<bald_layout_merge_types::LinkOrderTarget>>,
}
pub fn attribute_phdrs(outsecs: &[OutputSection], arch: bald_elf_types::Arch) -> u64 {
    if arch.is_riscv() {
        outsecs.iter().filter(|s| s.sh_type == bald_elf_types::SHT_RISCV_ATTRIBUTES).count() as u64
    } else {
        0
    }
}
fn live_relro(
    pass: &PassResult,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    lld: bool,
    declared: bool,
) -> Option<RelroBounds> {
    let loaded = |at| (pass.segments.iter()).any(|s| (s.vaddr..s.vaddr + s.memsz).contains(&at));
    pass.relro.and_then(|mut bounds| {
        if !lld && !declared {
            // TLS NOBITS does not occupy the process image. A script can
            // leave an unmapped page between it and the first loaded RELRO
            // section, so the protection must begin inside an actual LOAD.
            bounds.start = pass
                .segments
                .iter()
                .filter(|segment| {
                    segment.memsz != 0
                        && order
                            .get(segment.first)
                            .map(|id| &outsecs[*id])
                            .is_some_and(|section| (bounds.start..bounds.content_end).contains(&section.addr))
                })
                .map(|segment| segment.vaddr.max(bounds.start))
                .min()?;
        }
        (outsecs.iter())
            .any(|section| {
                section.flags & SHF_ALLOC != 0
                    && section.size > 0
                    && (bounds.start..bounds.content_end).contains(&section.addr)
                    && loaded(section.addr)
            })
            .then_some(bounds)
    })
}
fn assign(
    inputs: AssignInputs<'_>,
    outsecs: &mut [OutputSection],
    plans: &[ScriptSecPlan],
    anchors: &[i64],
    placements: &mut [&mut [Placement]],
    extras: u64,
    arch: bald_elf_types::Arch,
) -> Result<Assigned> {
    let AssignInputs {
        check_sections,
        sections: sc,
        early_defined,
        order,
        script_dots,
        object_symbols: mut objsyms,
        provided_symbols: provided,
        base,
        page,
        segments,
        headerless,
        load_headers,
        lld,
        relro_phdr,
        default_snapshot,
    } = inputs;
    let initial = default_snapshot
        .map(|(d, o)| bald_layout_builtin_reuse::positional_snapshot(d, outsecs, order, o))
        .transpose()?;
    let mut default_relro = initial.as_ref().and_then(|s| s.relro);
    let mut default_headers = initial.map_or(0, |s| s.headers_size);
    check_discarded_plt(sc, outsecs)?;
    let planned_attributes = attribute_phdrs(outsecs, arch);
    let dots = dot_offsets(script_dots);
    let bounds = linker_bounds(sc, outsecs, base, &objsyms, arch, order);
    objsyms.extend(bounds);
    let ReplayGeometry { linker_made, injected_tails, initial_nonempty } = prepare_replay(
        (arch, segments.paging == bald_layout_placement::Paging::OMagic),
        sc,
        outsecs,
        plans,
        placements,
    )?;
    let fixed_extras = extras
        .checked_sub(planned_attributes + u64::from(relro_phdr))
        .context("attribute program-header count exceeds planned extras")?;
    let declared = (!sc.phdrs().is_empty()).then(|| phdr_count(sc, outsecs, order, arch));
    let nseg = order.iter().filter(|section| outsecs[**section].flags & SHF_ALLOC != 0).count().clamp(1, 8) as u64;
    let mut room = HeaderRoom::new(lld, declared, nseg, extras);
    let mut prev: FxHashMap<Vec<u8>, SectionSnapshot> = FxHashMap::default();
    let mut last: Option<SettledState> = None;
    let unclosed = sc.leaves_data_segment_open().then_some(bald_script_relro_types::RelroAdjustment::Unclosed);
    let mut relro_adjuster = relro::Adjuster::default();
    let mut common_block = None;
    let mut merge_bases = Vec::new();
    let empty_retention = bald_script_empty_policy::Retention::with_provided(sc, provided);
    let most = std::cell::LazyCell::new(|| bald_layout_script_replay::rounds::most(sc, plans));
    let mut round = 0;
    while round < 32 || round < *most {
        round += 1;
        refresh_objsyms(&mut objsyms, placements);
        bald_layout_script_state::refresh_merged_symbols(&mut objsyms, &merge_bases);
        bald_layout_script_state::refresh_common_symbols(&mut objsyms, common_block);
        let objsyms_view = &objsyms;
        let declared = room.declared;
        let predicted =
            (lld && declared.is_none() && !headerless && segments.paging == bald_layout_placement::Paging::Demand)
                .then(|| {
                    room.extras
                        + bald_layout_script_segments::lld::header_loads_prepared(
                            outsecs,
                            order,
                            segments,
                            sc,
                            &empty_retention,
                            if last.is_none() { &initial_nonempty } else { &[] },
                        )
                });
        let header_count = room.table(predicted);
        let headers_size = ehdr_size(arch) + header_count * phdr_size(arch);
        if let Some((diagnostics, mut options)) = default_snapshot
            && default_headers != headers_size
        {
            options.minimum_headers = headers_size;
            default_relro = bald_layout_builtin_reuse::positional_snapshot(diagnostics, outsecs, order, options)?.relro;
            default_headers = headers_size;
        }
        let by_command = bald_layout_script_empty::headers::by_command(outsecs);
        let (mut pass, queries) = bald_layout_script_walk::one_pass(
            outsecs,
            placements,
            &PassInputs {
                index: Default::default(),
                reserved_loads: room.loads,
                empty_retention: empty_retention.for_pass(),
                layout: ScriptLayoutInputs {
                    sections: sc,
                    early_defined,
                    order,
                    by_command: &by_command,
                    script_dots,
                    object_symbols: objsyms_view,
                    provided_symbols: provided,
                    base,
                    page,
                    segments,
                    headerless,
                    load_headers,
                    always_made: EmptySections::made(arch),
                },
                plans,
                anchors,
                dots: &dots,
                previous_sections: &prev,
                previous_relro_len: last.as_ref().map_or(unclosed, |last| last.relro),
                previous_symbols: last
                    .as_ref()
                    .map(|last| ScriptSymbols { values: &last.symbols, sections: &last.symbol_sections }),
                headers_size,
                assign_addresses: true,
                relocatable: false,
                lld,
                injected_tails: &injected_tails,
                linker_made: &linker_made,
                check_sections,
            },
            arch,
        )?;
        bald_layout_script_defaults::apply(
            sc,
            outsecs,
            order,
            (arch, page, segments.separate_code),
            &mut pass,
            Some(&queries),
        );
        if sc.default_precedes && relro_phdr && pass.relro.is_none() {
            pass.relro = default_relro.map(|(start, end)| RelroBounds {
                data_start: start,
                start,
                content_end: end,
                prefix_end: end,
                region_end: bald_layout_script_relro::page_end(outsecs, end, page),
                align: outsecs
                    .iter()
                    .filter(|section| (start..end).contains(&section.addr))
                    .fold(1, |align, section| align.max(section.align)),
            });
        }
        common_block = pass.replayed.bases.commons;
        merge_bases.clone_from(&pass.replayed.bases.merged);
        let segment_count = pass.segments.len();
        // LLD makes (and later drops) a PT_PHDR and header LOAD only for
        // demand-paged output: not under -N/-n.
        let dropped = 2 * u64::from(
            lld && !headerless
                && segments.paging == bald_layout_placement::Paging::Demand
                && declared.is_none()
                && !pass.segments.iter().any(|s| s.offset == 0 && s.filesz >= headers_size),
        );
        let live_relro = live_relro(&pass, outsecs, order, inputs.lld, declared.is_some());
        let has_relro = relro_phdr && live_relro.is_some();
        let made = Made {
            loads: segment_count as u64,
            extras: fixed_extras + attribute_phdrs(outsecs, arch) + u64::from(has_relro),
            declared: declared.map(|_| phdr_count(sc, outsecs, order, arch)),
            dropped,
        };
        let sections: Vec<(u64, u64)> = outsecs.iter().map(|section| (section.addr, section.lma.get())).collect();
        let next_relro =
            if lld || unclosed.is_some() { unclosed } else { relro_adjuster.next(pass.relro, outsecs, order) };
        let repeats = |previous: &SettledState| {
            // A field that has no part in the comparison is an unused variable, and Bald does not build.
            let SettledState {
                segment_count: loads,
                sections: places,
                symbols,
                symbol_sections,
                common_block: commons,
                relro,
                counters,
            } = previous;
            *loads == segment_count
                && *places == sections
                && *symbols == pass.symbols
                && *symbol_sections == pass.symbol_sections
                && *commons == common_block
                && *relro == next_relro
                && *counters == pass.replayed.counters
        };
        let settled = room.settled(header_count, &made) && last.as_ref().is_some_and(repeats);
        if settled {
            bald_layout_script_replay::refuse_moved_back(pass.replayed.moved_back, outsecs)?;
            let mut overlap = None;
            if check_sections && !sc.noinhibit_exec && pass.address_diagnostics.iter().any(|(error, _)| *error) {
                let errors = pass.address_diagnostics.iter().filter(|(error, _)| *error);
                let message = errors.map(|(_, message)| message.as_str()).collect::<Vec<_>>().join("\n");
                if !arch.relaxes_code() {
                    return Err(bald_error::settled_layout("", message.as_bytes()));
                }
                overlap = Some(message);
            }
            let assertion_failure = if sc.noinhibit_exec {
                for message in &pass.assertion_failures {
                    sc.lazy_warnings
                        .push_once(format!("linker script assertion failed: {}", String::from_utf8_lossy(message)));
                }
                None
            } else {
                pass.assertion_failures.first().cloned()
            };
            let mut warnings: Vec<String> = pass
                .address_diagnostics
                .iter()
                .filter(|(error, _)| !error || sc.noinhibit_exec)
                .map(|(_, message)| message.clone())
                .collect();
            let mut phdrs = if declared.is_some() {
                let (headers, messages) = declared_phdrs(&DeclaredPhdrInputs {
                    anchors,
                    sections: sc,
                    output_sections: outsecs,
                    order,
                    load_segments: &pass.segments,
                    symbols: ScriptSymbols { values: &pass.symbols, sections: &pass.symbol_sections },
                    object_symbols: objsyms_view,
                    headers_size,
                    page_size: page,
                    arch,
                    lld,
                    relro: live_relro.map(|bounds| (bounds.start, bounds.region_end)),
                })?;
                warnings.extend(messages);
                Some(headers)
            } else {
                None
            };
            if phdrs.is_some() {
                bald_layout_script_phdr_members::apply_note_types(sc, outsecs, order, anchors)?;
            }
            let relro = live_relro
                .map(|bounds| {
                    let size = bounds.region_end.checked_sub(bounds.start).ok_or_else(|| {
                        bald_error::invalid_invocation(
                            "DATA_SEGMENT_RELRO_END: the RELRO region wraps around the address space",
                        )
                    })?;
                    Ok::<_, anyhow::Error>((bounds.start, size))
                })
                .transpose()?;
            let mut pass = pass;
            if let Some(headers) = &mut phdrs {
                apply_at_padding(sc, outsecs, order, anchors, headers, &mut pass.file_offset, page)?;
            }
            // (lld's region ends with its `.relro_padding`, past the LOAD.)
            if phdrs.is_none()
                && let Some(bounds) = live_relro
                && let Some(segment) = pass.segments.iter_mut().find(|s| {
                    let end = s.vaddr + s.memsz;
                    s.vaddr <= bounds.start && bounds.content_end <= end
                })
            {
                segment.memsz = segment.memsz.max(bounds.region_end - segment.vaddr);
                pass.image_end = pass.image_end.max(bounds.region_end);
            }
            // x32 keeps full offsets. RV32 and PPC32 save branch targets before narrowing in prepare.
            if arch.is_32bit() && arch != Arch::X32 && !branch_expressions(arch) {
                pass.symbols.values_mut().for_each(|v| *v &= u64::from(u32::MAX));
            }
            return Ok(Assigned {
                warnings,
                plan: Plan {
                    segments: pass.segments,
                    // No more headers than the table the layout made room for.
                    phnum: phdrs.as_ref().map_or(room.rows(header_count), |headers| headers.len() as u64),
                    headers_size,
                    file_off: pass.file_offset,
                    image_end: pass.image_end,
                    symbols: pass.symbols,
                    symbol_sections: pass.symbol_sections,
                    phdrs,
                    relro,
                    replayed: pass.replayed,
                    regions: pass.regions,
                    assertion_failure,
                    overlap,
                },
                object_symbols: objsyms,
                link_order_targets: None,
            });
        }
        room.advance(header_count, &made);
        let grown = std::mem::replace(&mut prev, bald_layout_script_empty::snapshots(outsecs));
        if !lld && !sc.regions().is_empty() {
            bald_layout_script_empty::keep_allocated(&mut prev, &grown);
        }
        for (name, &(address, _)) in &pass.replayed.empty.listed {
            let empty = SectionSnapshot::new(
                address,
                pass.replayed.empty.load_addresses.get(name).copied().unwrap_or(address),
                0,
            );
            prev.entry(name.clone()).or_insert(empty);
        }
        last = Some(SettledState {
            segment_count,
            sections,
            symbols: pass.symbols,
            symbol_sections: pass.symbol_sections,
            common_block,
            relro: next_relro,
            counters: pass.replayed.counters,
        });
    }
    Err(bald_error::invalid_invocation(
        "the script's layout does not settle: an expression and the addresses \
         it produces keep changing each other",
    ))
}
/// A script's symbol values, and the section ld gives each.
type SymbolMaps = (FxHashMap<Vec<u8>, u64>, FxHashMap<Vec<u8>, SymbolSection>);
pub struct InsertSymbols {
    pub symbols: SymbolMaps,
    pub replayed: Replayed,
    pub replayed_sections: FxHashSet<OutputSectionId>,
    pub regions: Vec<bald_layout_script_types::MemoryRegionUsage>,
    pub assigned_regions: Vec<Option<usize>>,
    assertion_failures: Vec<Vec<u8>>,
    /// Refreshed input-symbol offsets when nonallocated bodies moved them.
    pub objects: Option<FxHashMap<Vec<u8>, ObjSym>>,
}
impl InsertSymbols {
    pub fn check_assertions(&self) -> Result<()> {
        check_assertions(&self.assertion_failures)
    }
}
/// Stable backend payloads and linker-added tails across address replay.
pub struct ReplayGeometry {
    pub linker_made: Vec<bald_layout_script_types::LinkerMade>,
    injected_tails: Vec<u64>,
    /// Provisional payloads used only to predict headers before the first walk.
    initial_nonempty: Vec<bool>,
}
pub fn prepare_replay(
    (arch, omagic): (bald_elf_types::Arch, bool),
    sc: &Sections,
    outsecs: &mut [OutputSection],
    plans: &[ScriptSecPlan],
    placements: &mut [&mut [Placement]],
) -> Result<ReplayGeometry> {
    let mut linker_made = bald_layout_bin_script::linker_made(outsecs);
    let mut empty_inputs_added = false;
    let mut injected_tails = vec![0u64; outsecs.len()];
    let mut initial_nonempty = if sc.lld { vec![false; outsecs.len()] } else { Vec::new() };
    for plan in plans {
        validation::noload_tables(plan, &outsecs[plan.out_sec], &linker_made, sc.lld)?;
        if plan.items.iter().any(|item| matches!(item, ScriptItem::Synthetic { .. })) {
            if !empty_inputs_added {
                bald_layout_script_replay::backend::add_empty_inputs(&mut linker_made, arch, outsecs, sc);
                empty_inputs_added = true;
            }
            backend(plan, &outsecs[plan.out_sec], &linker_made, sc.lld)?;
            apply_backend_inputs(plan, &linker_made, outsecs, sc, (false, sc.lld, omagic));
        }
        let provisional = replay_script_section(plan, 0, &linker_made, placements, None)?.size;
        let section = plan.out_sec.index();
        *initial_nonempty.get_mut(section).unwrap_or(&mut false) = provisional != 0;
        injected_tails[section] = outsecs[section].size.saturating_sub(provisional);
    }
    Ok(ReplayGeometry { linker_made, injected_tails, initial_nonempty })
}
pub struct SymbolReplay<'a> {
    pub defer_assertions: bool,
    pub geometry: Option<&'a ReplayGeometry>,
    /// `bald_layout_default_queries::data_ends`.
    pub data_ends: Option<(u64, u64, Option<u64>)>,
}
/// Evaluate INSERT symbols against builtin geometry, replaying addressed bodies.
pub fn symbols(
    arch: bald_elf_types::Arch,
    inputs: ScriptLayoutInputs<'_>,
    outsecs: &mut [OutputSection],
    placements: &mut [&mut [Placement]],
    headers_size: u64,
    plans: &[ScriptSecPlan],
    replay: SymbolReplay<'_>,
) -> Result<InsertSymbols> {
    let SymbolReplay { defer_assertions, geometry, data_ends } = replay;
    let dots = dot_offsets(inputs.script_dots);
    let relayout = geometry.is_some() || bald_script_inserts::needs_address_reflow(inputs.sections);
    // Address-sensitive INSERT bodies also replay during geometry convergence.
    let replay_nonallocated = relayout || plans.iter().any(|plan| outsecs[plan.out_sec].flags & SHF_ALLOC == 0);
    let replayed_sections: FxHashSet<_> = plans
        .iter()
        .filter(|plan| {
            (plan.address_sensitive || inputs.sections.insert().is_some())
                && (relayout || inputs.sections.insert().is_some() || outsecs[plan.out_sec].flags & SHF_ALLOC == 0)
        })
        .map(|plan| plan.out_sec)
        .collect();
    let bounds = linker_bounds(inputs.sections, outsecs, inputs.base, inputs.object_symbols, arch, inputs.order);
    let moved_inputs = !replayed_sections.is_empty();
    let mut objects = std::borrow::Cow::Borrowed(inputs.object_symbols);
    if moved_inputs || !bounds.is_empty() {
        objects.to_mut().extend(bounds);
    }
    if let Some((data, image, bss)) = data_ends {
        let ends = (data, image, inputs.base + if inputs.headerless { 0 } else { headers_size });
        for symbol in objects.to_mut().values_mut() {
            symbol.settle(outsecs, ends, bss);
        }
    }
    let bss = geometry
        .filter(|_| !inputs.sections.lld)
        .and_then(|_| {
            outsecs.iter().position(|s| s.name.as_ref() == b".bss" && s.script_index().is_none() && s.size != 0)
        })
        .map(|i| (i, outsecs[i].size));
    let mut previous: Option<PassResult> = None;
    let mut placed = bald_layout_script_empty::snapshots(outsecs);
    let most = std::cell::LazyCell::new(|| bald_layout_script_replay::rounds::most(inputs.sections, plans));
    let mut round = 0;
    while round < 32 || round < *most {
        round += 1;
        if let Some((i, size)) = bss {
            let end = outsecs[i]
                .addr
                .checked_add(size)
                .and_then(|end| bald_arithmetic::checked_align_up_pow2(end, arch.word_size()))
                .context("GNU BSS end alignment overflow")?;
            outsecs[i].size = end - outsecs[i].addr;
        }
        if moved_inputs {
            refresh_objsyms(objects.to_mut(), placements);
            if let Some(last) = &previous {
                bald_layout_script_state::refresh_merged_symbols(objects.to_mut(), &last.replayed.bases.merged);
            }
            refresh_common_symbols(objects.to_mut(), previous.as_ref().and_then(|pass| pass.replayed.bases.commons));
        }
        let by_command = bald_layout_script_empty::headers::by_command(outsecs);
        let (mut pass, queries) = bald_layout_script_walk::one_pass(
            outsecs,
            placements,
            &PassInputs {
                index: Default::default(),
                reserved_loads: 0,
                empty_retention: Default::default(),
                layout: ScriptLayoutInputs { object_symbols: &objects, by_command: &by_command, ..inputs },
                plans,
                anchors: &[],
                dots: &dots,
                previous_sections: &placed,
                previous_relro_len: None,
                previous_symbols: previous
                    .as_ref()
                    .map(|last| ScriptSymbols { values: &last.symbols, sections: &last.symbol_sections }),
                headers_size,
                assign_addresses: false,
                relocatable: false,
                lld: inputs.sections.lld,
                injected_tails: geometry.map_or(&[], |geometry| geometry.injected_tails.as_slice()),
                linker_made: geometry.map_or(&[], |geometry| geometry.linker_made.as_slice()),
                check_sections: true,
            },
            arch,
        )?;
        bald_layout_script_defaults::apply(
            inputs.sections,
            outsecs,
            inputs.order,
            (arch, inputs.page, inputs.segments.separate_code),
            &mut pass,
            Some(&queries),
        );
        let next = replay_nonallocated.then(|| {
            let mut next = bald_layout_script_empty::snapshots(outsecs);
            for (name, &(address, _)) in &pass.replayed.empty.listed {
                next.entry(name.clone()).or_insert_with(|| {
                    SectionSnapshot::new(
                        address,
                        pass.replayed.empty.load_addresses.get(name).copied().unwrap_or(address),
                        0,
                    )
                });
            }
            next
        });
        let repeated = previous.as_ref().is_some_and(|last| {
            last.symbols == pass.symbols
                && last.replayed.counters == pass.replayed.counters
                && last.symbol_sections == pass.symbol_sections
                && next.as_ref().is_none_or(|next| *next == placed)
        });
        if repeated {
            bald_layout_script_replay::refuse_moved_back(pass.replayed.moved_back, outsecs)?;
            if !defer_assertions && !inputs.sections.noinhibit_exec {
                check_assertions(&pass.assertion_failures)?;
            }
            let mut pass = pass;
            if inputs.sections.noinhibit_exec {
                for message in pass.assertion_failures.drain(..) {
                    inputs
                        .sections
                        .lazy_warnings
                        .push_once(format!("linker script assertion failed: {}", String::from_utf8_lossy(&message)));
                }
            }
            if arch.is_32bit() && arch != Arch::X32 && !branch_expressions(arch) {
                pass.symbols.values_mut().for_each(|value| *value &= u64::from(u32::MAX));
            }
            return Ok(InsertSymbols {
                symbols: (pass.symbols, pass.symbol_sections),
                replayed: pass.replayed,
                replayed_sections,
                regions: pass.regions,
                assigned_regions: pass.assigned_regions,
                assertion_failures: pass.assertion_failures,
                objects: matches!(objects, std::borrow::Cow::Owned(_)).then(|| objects.into_owned()),
            });
        }
        if let Some(next) = next {
            placed = next;
        }
        previous = Some(pass);
    }
    Err(bald_error::invalid_invocation(
        "the script's symbols do not settle: their expressions keep changing each other",
    ))
}
#[cold]
pub fn kept_backend_inputs(
    outsecs: &[OutputSection],
    arch: bald_elf_types::Arch,
    script: Option<&Sections>,
    plans: &[ScriptSecPlan],
) -> Vec<bool> {
    let Some(script) = script else {
        return Vec::new();
    };
    let mut kept = vec![false; outsecs.len()];
    for plan in plans {
        kept[plan.out_sec.index()] = plan.kept_inputs();
    }
    let mut made = bald_layout_bin_script::linker_made(outsecs);
    bald_layout_script_replay::backend::add_empty_inputs(&mut made, arch, outsecs, script);
    for input in made {
        if let Some(bald_script_sections::Place::Into { rank, keep: true, .. }) =
            script.place(script.linker_file(), input.name, input.flags)
            && let Some(index) = outsecs.iter().position(|output| {
                bald_layout_script_types::output_description(script, output).is_some_and(|description| {
                    description
                        .body
                        .iter()
                        .any(|item| matches!(item, bald_script_sections::SecCommand::Input(spec) if spec.rank == rank))
                })
            })
        {
            kept[index] = true;
        }
    }
    kept
}
#[cold]
pub fn keep_empty_common(
    plans: &mut [ScriptSecPlan],
    section: Option<OutputSectionId>,
    populated: bool,
    script: Option<&Sections>,
) {
    if populated
        && script.is_some_and(|script| {
            let Some(bald_script_sections::Place::Into { rank, .. }) = script.common_place() else { return false; };
            script.commands().iter().any(|command| matches!(command, bald_script_sections::Command::Output(output) if output.body.iter().any(|item| matches!(item, bald_script_sections::SecCommand::Input(spec) if spec.keep && spec.rank == rank))))
        })
        && let Some(plan) = plans.iter_mut().find(|plan| Some(plan.out_sec) == section)
    {
        plan.input_policy |= 2;
    }
}

/// Resolve metadata hosts before orphan placement and PT_NOTE header counting.
#[cold]
pub fn prepare_note_types(
    script: Option<&Sections>,
    plans: &[ScriptSecPlan],
    outsecs: &mut [OutputSection],
    made: &[bald_layout_script_types::LinkerMade],
    omagic: bool,
) {
    let Some(script) = script else {
        return;
    };
    for plan in plans.iter().filter(|plan| {
        plan.items
            .iter()
            .any(|item| matches!(item, ScriptItem::Synthetic { name } if bald_layout_script_types::metadata_name(name)))
    }) {
        let section = plan.out_sec.index();
        let attributes = plan.items.iter().any(|item| {
            matches!(item, ScriptItem::Synthetic { name }
            if matches!(*name, b".riscv.attributes" | b".ARM.attributes" | b".gnu.attributes")
                && made.iter().any(|input| input.name == *name))
        });
        let saved = (outsecs[section].flags, outsecs[section].sh_type);
        apply_backend_inputs(plan, made, outsecs, script, (false, script.lld, omagic));
        // Replay determines padding later, but a generated payload already
        // makes its host nonempty for orphan placement and PT_NOTE counting.
        for item in &plan.items {
            if let ScriptItem::Synthetic { name } = item
                && let Some(input) = made.iter().find(|input| input.name == *name)
            {
                outsecs[section].size = outsecs[section].size.max(input.size);
            }
        }
        if attributes {
            outsecs[section].flags = saved.0;
            if plan.noload()
                || bald_layout_script_types::output_description(script, &outsecs[section])
                    .is_some_and(|description| description.nonalloc)
            {
                outsecs[section].sh_type = saved.1;
            }
        }
    }
}

/// Restore attribute-host allocation before orphan placement sees the section.
#[cold]
#[expect(clippy::wildcard_enum_match_arm)]
pub fn initialize_attribute_hosts(
    plans: &mut [ScriptSecPlan],
    outsecs: &mut [OutputSection],
    own: &[(OutputSectionId, u64)],
    script: Option<&Sections>,
) -> Result<()> {
    let Some(script) = script else { return Ok(()) };
    let mut made = bald_layout_bin_script::linker_made(outsecs);
    for input in &mut made {
        if let Some((_, size)) = own.iter().find(|(id, _)| Some(*id) == input.id) {
            input.size = *size;
        }
    }
    for plan in plans {
        if !plan.items.iter().any(|item| matches!(item, ScriptItem::Synthetic { name } if matches!(*name, b".riscv.attributes" | b".ARM.attributes" | b".gnu.attributes")))
            { continue; }
        plan.zero_contents |= plan.noload();
        let output = &mut outsecs[plan.out_sec];
        if plan.items.iter().any(|item| {
            matches!(item, ScriptItem::Input { .. } | ScriptItem::Commons { .. } | ScriptItem::Merged { .. })
        }) {
            update_attribute_flags(plan, output, &made, script, 0);
            continue;
        }
        let saved = output.size;
        if plan.items.iter().all(|item| matches!(item, ScriptItem::Symbol { .. } | ScriptItem::Synthetic { .. })) {
            // Input alignment alone cannot allocate attribute storage.
            output.size = 0;
            update_attribute_flags(plan, output, &made, script, 0);
            output.size = saved;
            continue;
        }
        let description = bald_layout_script_types::output_description(script, output);
        let address = description
            .and_then(|description| description.addr.as_ref())
            .and_then(|address| match address {
                bald_script_expr::Expr::Num(value) => Some(*value),
                _ => None,
            })
            .unwrap_or(0);
        let deferred_address = description.is_some_and(|description| {
            description.has_fixed_addr() && !matches!(description.addr, Some(bald_script_expr::Expr::Num(_)))
        });
        let replay = replay_script_section(plan, address, &made, &mut [], None)?;
        output.size = replay.size;
        let attributes = update_attribute_flags(plan, output, &made, script, replay.synthetic_padding);
        if attributes
            && plan.items.iter().any(|item| {
                matches!(item, ScriptItem::SetDot { .. })
                    || deferred_address && matches!(item, ScriptItem::Align(n) if *n > 1)
            })
            && !bald_layout_script_types::output_description(script, output)
                .is_some_and(|description| description.nonalloc)
        {
            output.flags |= bald_elf_types::SHF_ALLOC;
            if plan.noload() {
                output.sh_type = bald_elf_types::SHT_NOBITS;
            }
        }
        output.size = saved;
    }
    Ok(())
}
