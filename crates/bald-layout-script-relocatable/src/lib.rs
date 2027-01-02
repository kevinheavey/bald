//! A linker script in a relocatable (`-r`) link. GNU ld walks the script
//! there as it does for an executable: each section the script describes
//! takes the location counter's address (an orphan takes 0, and the walk
//! goes on from its end), its body's `. = ALIGN(...)` is measured against
//! that address, and the script's symbols are defined in the output.

use anyhow::Result;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_NOTE};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Placements;
use bald_layout_script_order::{anchors, fed_sections, order_keys};
use bald_layout_script_state::{PassInputs, ScriptLayoutInputs, ScriptSymbols};
use bald_resolve_types::{Definition, Resolution};
use bald_script_expr::eval::SymbolSection;
use bald_script_sections::Sections;
use bald_script_symbol_types::snapshots::SectionSnapshot;
use rustc_hash::{FxHashMap, FxHashSet};

/// What the script assigned: each symbol's address, and the section ld
/// gives it.
pub struct Symbols {
    type_choices: Option<Box<bald_script_type_choices::Choices>>,
    pub memory_cursor: u64,
    pub warnings: Vec<String>,
    values: FxHashMap<Vec<u8>, u64>,
    sections: FxHashMap<Vec<u8>, SymbolSection>,
    pub note_offsets: Vec<(OutputSectionId, u64, u64)>,
}

impl Symbols {
    pub fn apply_types(
        &self,
        script: Option<&Sections>,
        files: &[bald_input_types::FileRef<'_>],
        resolution: &mut Resolution<'_>,
    ) {
        if let (Some(script), Some(choices)) = (script, self.type_choices.as_deref()) {
            bald_script_symbol_types::apply_choices(script, files, resolution, choices);
        }
    }

    pub fn view(&self) -> ScriptSymbols<'_> {
        ScriptSymbols { values: &self.values, sections: &self.sections }
    }
}

/// Without a script, GNU ld's `-r` still orders sections as its default script
/// does: code, read-only data, TLS, data, zeroes, then what is not loaded.
/// Loaders of relocatable files, such as Zephyr's, map each kind as one range.
pub fn group_by_kind(bin: &mut Bin<'_>) {
    let kind = |section: &OutputSection| match section.flags {
        flags if flags & SHF_ALLOC == 0 => 8,
        flags if flags & SHF_TLS != 0 => 5,
        flags if flags & SHF_WRITE != 0 => 6 + u8::from(section.sh_type == SHT_NOBITS),
        flags if flags & SHF_EXECINSTR != 0 => match section.name.as_ref() {
            b".init" => 1,
            b".fini" => 3,
            _ => 2,
        },
        _ if section.sh_type == SHT_NOTE => 0,
        _ => 4,
    };
    let sections = &bin.outsecs.secs;
    if sections.is_sorted_by_key(kind) {
        return;
    }
    let mut order: Vec<OutputSectionId> = (0..sections.len()).map(OutputSectionId::from_usize_unchecked).collect();
    order.sort_by_key(|&section| kind(&sections[section]));
    bin.script_aux.set_order(order);
}

/// Address the output sections of `bin` as ld's `-r` walk does, replay the
/// script's section bodies there, and evaluate its symbols. Values are
/// retained at expression width; symbol publication narrows ELF32 fields.
pub fn assign(
    sc: &Sections,
    bin: &mut Bin<'_>,
    resolution: &Resolution<'_>,
    files: &[bald_input_types::FileRef<'_>],
    arch: bald_elf_types::Arch,
    early_defined: Option<&bald_script_early::SortedFacts>,
) -> Result<Symbols> {
    let page = arch.default_max_page_size();
    // A PROVIDE takes effect where something referenced the name and
    // nothing else defined it.
    let provided: FxHashSet<_> = sc
        .effective_assignments()
        .filter(|a| {
            a.provide
                && if sc.lld {
                    resolution.active_provide(a.name.as_bytes())
                } else {
                    resolution.lookup(a.name.as_bytes()).is_some_and(|g| matches!(g.def, Definition::LinkerDefined))
                }
        })
        .map(|a| a.id)
        .collect();
    let provided = &provided;
    let mixed = mixed_link_order_plans(bin, sc.lld);
    let outsecs = &mut bin.outsecs.secs;
    let linker_made: Vec<_> =
        bald_layout_bin_script::linker_made(outsecs).into_iter().filter(|input| input.size != 0).collect();
    for plan in &mut bin.script_plans {
        bald_layout_script_types::partial_noload_array(plan, &mut outsecs[plan.out_sec]);
        if plan.items.iter().any(|item| matches!(item, bald_layout_script_types::ScriptItem::Synthetic { .. })) {
            bald_layout_bin_script::apply_backend_inputs(plan, &linker_made, outsecs, sc, (true, sc.lld, false));
        }
        if plan.name_derived_note()
            && bald_layout_script_types::restore_script_only_note_type(plan, &mut outsecs[plan.out_sec], &linker_made)
            && plan.noload()
        {
            plan.zero_contents = true;
        }
    }
    if bin.metadata.riscv_attributes.is_some() {
        bald_layout_script_pass::initialize_attribute_hosts(&mut bin.script_plans, outsecs, &[], Some(sc))?;
    }
    if !sc.lld {
        for (insert, commands) in sc.insert_groups() {
            bald_layout_insert_contract::validate(sc, arch, insert.anchor_bytes(), commands)?;
            if !default_relocation_statement(arch, insert.anchor_bytes()) {
                bald_layout_insert_contract::require_statement(sc, arch, insert.anchor_bytes())?;
            }
        }
    }
    let hidden = hide_absent_backend_plans(sc, &mut bin.script_plans, outsecs, &linker_made);
    let fed = fed_sections(outsecs, &bin.placements);
    let mut order: Vec<OutputSectionId> = (0..outsecs.len()).map(OutputSectionId::from_usize_unchecked).collect();
    if !hidden.is_empty() {
        order.retain(|section| !hidden.contains(section));
    }
    let retention = sc.lld.then(|| bald_script_empty_policy::Retention::with_provided(sc, provided));
    let anchors = if sc.lld && sc.insert().is_none() {
        bald_layout_script_order::relocatable_order(sc, outsecs, &mut order)
    } else {
        let keys = order_keys(arch, sc, outsecs, &fed, retention.as_ref(), &[], &[]);
        order.sort_by_key(|section| keys[section.index()]);
        anchors(&keys)
    };
    bald_layout_script_absorb::drop_absorbed(sc, outsecs, &fed, &mut order);
    let dots: FxHashMap<_, _> = bin.script_aux.dots().iter().map(|d| (d.assignment, d.offset)).collect();
    let mut object_symbols = bald_script_object_values::object_symbols(
        Some(sc),
        resolution,
        files,
        &bin.placements,
        &bin.merge,
        &bin.script_merge,
    );
    bald_script_object_values::add_common_symbols(
        Some(sc),
        resolution,
        bin.common_sec,
        &bin.common_offsets,
        &mut object_symbols,
    );
    let mut previous: Option<Symbols> = None;
    let mut snapshot = FxHashMap::default();
    let mut common_block = None;
    let mut counters = Vec::new();
    let most = std::cell::OnceCell::new();
    let mut round = 0;
    while round < 32 || round < *most.get_or_init(|| bald_layout_script_replay::rounds::most(sc, &bin.script_plans)) {
        round += 1;
        bald_layout_script_state::refresh_objsyms(&mut object_symbols, &bin.placements);
        bald_layout_script_state::refresh_common_symbols(&mut object_symbols, common_block);
        let (pass, _) = bald_layout_script_walk::one_pass(
            outsecs,
            &mut bin.placements,
            &PassInputs {
                index: Default::default(),
                reserved_loads: 0,
                empty_retention: Default::default(),
                layout: ScriptLayoutInputs {
                    sections: sc,
                    early_defined,
                    order: &order,
                    by_command: &[],
                    script_dots: bin.script_aux.dots(),
                    object_symbols: &object_symbols,
                    provided_symbols: provided,
                    base: 0,
                    page,
                    segments: bald_layout_placement_rules::SegmentRules::gnu(false),
                    headerless: false,
                    load_headers: false,
                    always_made: &[],
                },
                plans: &bin.script_plans,
                anchors: &anchors,
                dots: &dots,
                previous_sections: &snapshot,
                previous_relro_len: None,
                previous_symbols: previous.as_ref().map(|p| ScriptSymbols { values: &p.values, sections: &p.sections }),
                headers_size: bald_layout_placement::ehdr_size(arch),
                assign_addresses: true,
                relocatable: true,
                lld: sc.lld,
                injected_tails: &[],
                linker_made: &linker_made,
                check_sections: true,
            },
            arch,
        )?;
        let mut reordered = false;
        for &idx in &mixed {
            reordered |= order_by_load_address(&mut bin.script_plans[idx], files, outsecs, &bin.placements);
        }
        let common_settled = common_block == pass.replayed.bases.commons;
        common_block = pass.replayed.bases.commons;
        let next: FxHashMap<Vec<u8>, SectionSnapshot> = outsecs
            .iter()
            .filter(|o| o.script_name_primary)
            .map(|o| (o.name.to_vec(), SectionSnapshot::new(o.addr, o.lma.get(), o.size)))
            .collect();
        let settled = !reordered
            && common_settled
            && next == snapshot
            && counters == pass.replayed.counters
            && previous.as_ref().is_some_and(|p| p.values == pass.symbols && p.sections == pass.symbol_sections);
        snapshot = next;
        if settled {
            bald_layout_script_replay::refuse_moved_back(pass.replayed.moved_back, outsecs)?;
            if sc.noinhibit_exec {
                for message in &pass.assertion_failures {
                    sc.lazy_warnings
                        .push_once(format!("linker script assertion failed: {}", String::from_utf8_lossy(message)));
                }
            }
            if !sc.noinhibit_exec
                && let Some(message) = pass.assertion_failures.first()
            {
                return Err(bald_error::settled_layout("linker script assertion failed: ", message));
            }
            let warnings = bald_layout_script_phdr::validate_relocatable_flags(
                sc,
                outsecs,
                ScriptSymbols { values: &pass.symbols, sections: &pass.symbol_sections },
                &object_symbols,
                page,
                arch,
            )?;
            bin.script_data = pass.replayed.data;
            bin.script_fills = pass.replayed.fills;
            bin.script_aux.set_dots(pass.replayed.dots);
            if let Some((section, base)) = common_block
                && bin.common_sec == Some(section)
            {
                for (_, offset) in &mut bin.common_offsets {
                    *offset += base;
                }
            }
            let values = pass.symbols;
            if order.len() != outsecs.len() || order.iter().enumerate().any(|(index, section)| section.index() != index)
            {
                bin.script_aux.set_order(order);
            } else {
                bin.script_aux.set_order(Vec::new());
            }
            return Ok(Symbols {
                type_choices: pass.replayed.type_choices,
                memory_cursor: pass.replayed.empty.memory_cursor.unwrap_or(0),
                warnings,
                values,
                sections: pass.symbol_sections,
                note_offsets: pass.replayed.bases.linker_contents,
            });
        }
        counters = pass.replayed.counters;
        previous = Some(Symbols {
            type_choices: None,
            memory_cursor: pass.replayed.empty.memory_cursor.unwrap_or(0),
            warnings: Vec::new(),
            values: pass.symbols,
            sections: pass.symbol_sections,
            note_offsets: Vec::new(),
        });
    }
    Err(bald_error::invalid_invocation(
        "the script's layout does not settle: an expression and the addresses \
         it produces keep changing each other",
    ))
}

/// Absent backend payloads do not create partial headers unless their address is read.
fn hide_absent_backend_plans(
    sc: &Sections,
    plans: &mut [bald_layout_script_types::ScriptSecPlan],
    outsecs: &mut [bald_layout_merge_types::OutputSection],
    made: &[bald_layout_script_types::LinkerMade],
) -> FxHashSet<OutputSectionId> {
    let absent: Vec<_> = plans
        .iter()
        .enumerate()
        .filter(|(_, plan)| {
            outsecs[plan.out_sec].size == 0
                && !plan.items.is_empty()
                && plan.items.iter().all(|item| {
                    matches!(item, bald_layout_script_types::ScriptItem::Synthetic { name }
                        if !made.iter().any(|input| input.name == *name && input.size != 0))
                })
        })
        .map(|(index, _)| index)
        .collect();
    if absent.is_empty() {
        return FxHashSet::default();
    }
    let addressed: FxHashSet<_> = bald_layout_script_flags::addressed_outputs(sc).into_iter().collect();
    let mut hidden = FxHashSet::default();
    for index in absent {
        let plan = &mut plans[index];
        let output = &mut outsecs[plan.out_sec];
        if !addressed.contains(output.name.as_ref()) {
            plan.input_policy |= 4;
            output.align = 0;
            hidden.insert(plan.out_sec);
        }
    }
    hidden
}

/// A repeated output with a leading self-reference marks mixed link-order
/// inputs. Only these plans can change order when the script assigns LMAs.
fn mixed_link_order_plans(bin: &Bin<'_>, lld: bool) -> Vec<usize> {
    if lld || bin.link_order_targets.len() < 2 {
        return Vec::new();
    }
    let mixed: FxHashSet<_> = bin
        .link_order_targets
        .windows(2)
        .filter(|pair| pair[0].section == pair[0].target && pair[0].section == pair[1].section)
        .map(|pair| pair[0].section)
        .collect();
    if mixed.is_empty() {
        return Vec::new();
    }
    bin.script_plans.iter().enumerate().filter_map(|(idx, plan)| mixed.contains(&plan.out_sec).then_some(idx)).collect()
}

/// GNU ld orders SHF_LINK_ORDER inputs by the load address of the
/// described input. Orphan text sections in a partial link all start at
/// zero, so a tie must use input order, even across different outputs.
fn order_by_load_address(
    plan: &mut bald_layout_script_types::ScriptSecPlan,
    files: &[bald_input_types::FileRef<'_>],
    outputs: &[bald_layout_merge_types::OutputSection],
    placements: &[Placements],
) -> bool {
    use bald_layout_script_types::ScriptItem;
    let key = |item: &ScriptItem| {
        let ScriptItem::Input { section, .. } = item else { return None };
        let fi = section.file().index();
        let header = &files[fi].sections[section.section().index()];
        if header.sh_flags & bald_elf_types::SHF_LINK_ORDER == 0 || header.sh_link == 0 {
            return None;
        }
        let target = placements[fi].get(header.sh_link as usize)?;
        let base = outputs[target.out_sec.output_section()?].lma.get();
        Some((base.wrapping_add(target.offset), *section))
    };
    let mut changed = false;
    for group in &mut plan.order_groups {
        let items = &mut plan.items[group.range_mut().clone()];
        for run in items.split_mut(|item| !matches!(item, ScriptItem::Input { .. })) {
            if !run.is_sorted_by_key(key) {
                run.sort_by_cached_key(key);
                changed = true;
            }
        }
    }
    changed
}

/// Whether GNU ld's default script for -r, which has a statement for the
/// relocations of each common section, describes the section `name`.
fn default_relocation_statement(arch: bald_elf_types::Arch, name: &[u8]) -> bool {
    let target = match name.strip_prefix(b".rela") {
        Some(target) if arch.uses_rela() || arch.is_arm() => target,
        Some(_) => return false,
        None => match name.strip_prefix(b".rel") {
            Some(target) if !arch.uses_rela() => target,
            _ => return false,
        },
    };
    match target {
        b".init" | b".text" | b".fini" | b".rodata" | b".data.rel.ro" | b".data" | b".tdata" | b".tbss" | b".ctors"
        | b".dtors" | b".got" | b".bss" | b".plt" => true,
        // The one or the other holds the slots of IFUNCs.
        b".ifunc" => !bald_layout_insert_contract::default_anchor(arch, b".iplt"),
        b".iplt" | b".ldata" | b".lbss" | b".lrodata" | b".sdata" | b".sbss" | b".sdata2" | b".sbss2"
        | b".branch_lt" | b".opd" | b".toc" | b".toc1" | b".tocbss" => {
            bald_layout_insert_contract::default_anchor(arch, target)
        }
        _ => false,
    }
}
