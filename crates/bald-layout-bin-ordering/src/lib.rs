pub mod gnu_text;
use anyhow::Result;
use bald_call_graph_sort as cgsort;
use bald_call_graph_types::{CallGraphProfileSort, NamedCallGraphEdge};
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_constructors::sort_gnu_inits;
use bald_layout_bin_names::{InitPriority, init_priority};
use bald_layout_bin_order::{
    Linked, Place, collect_call_graph, lay_out, lay_out_reordered, place_first, slot_advance, sort_linked,
    write_symbol_order,
};
use bald_layout_bin_script::splitmix64;
use bald_layout_bin_section_order as section_order;
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement};
use bald_layout_script_types::{OutSecs, ScriptItem, ScriptOrderGroup, ScriptSecPlan};
use bald_resolve_types::Resolution;
use bald_script_sort_kind::SortKind;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
pub fn sort_init_priority(
    files: &[FileRef],
    (relocatable, scripted, lld, sort_names): (bool, bool, bool, bool),
    deletions: &Deletions,
    priority_inputs: &[InputSectionId],
    script_plans: &mut [ScriptSecPlan],
    outsecs: &mut OutSecs,
    placements: &mut [&mut [Placement]],
) -> Result<()> {
    if relocatable || scripted {
        return Ok(());
    }
    let mut targets: Vec<OutputSectionId> = (0..outsecs.secs.len())
        .map(OutputSectionId::from_usize_unchecked)
        .filter(|&section| bald_layout_bin_names::is_init_priority_output(&outsecs.secs[section].name, lld))
        .collect();
    if targets.is_empty() {
        return Ok(());
    }
    for plan in script_plans {
        if let Some(target) = targets.iter().position(|&target| target == plan.out_sec) {
            targets.remove(target);
            sort_unclaimed_inits(files, (lld, sort_names), &outsecs.secs[plan.out_sec].name, plan);
        }
    }
    let mut per_target: Vec<Vec<(InputSectionId, InitPriority)>> = vec![Vec::new(); targets.len()];
    for &section in priority_inputs {
        let Some(os) = placements[section.file().index()][section.section().index()].out_sec.output_section() else {
            continue;
        };
        let Some(t) = targets.iter().position(|&target| target == os) else {
            continue;
        };
        let inm = input_name(files, section);
        per_target[t].push((section, init_priority(inm, &outsecs.secs[os].name, lld)));
    }
    for (&output_section, contribs) in targets.iter().zip(&mut per_target) {
        sort_inits(files, (lld, sort_names), &outsecs.secs[output_section].name, contribs);
        let inputs: Vec<_> = contribs.iter().map(|&(section, _)| section).collect();
        lay_out(files, deletions, placements, &mut outsecs.secs[output_section], &inputs)?;
    }
    Ok(())
}

fn input_name<'link>(files: &[FileRef<'link>], section: InputSectionId) -> &'link [u8] {
    let file = files[section.file().index()];
    file.section_name(&file.sections[section.section().index()])
}

/// The inputs a script leaves to the array it describes keep the order the
/// built-in layout gives them, after the script's own commands. LLD adds them
/// to a trailing input description and sorts that one as a whole.
#[cold]
fn sort_unclaimed_inits(files: &[FileRef], (lld, sort_names): (bool, bool), output: &[u8], plan: &mut ScriptSecPlan) {
    let Some((ScriptOrderGroup::Unsorted(unclaimed), described)) = plan.order_groups.split_last() else {
        return;
    };
    let mut range = unclaimed.clone();
    if range.is_empty() {
        return;
    }
    if lld
        && let Some(ScriptOrderGroup::Unsorted(last)) = described.last()
        && last.end == range.start
    {
        range.start = last.start;
    }
    // Of the legacy lists, LLD sorts the first input description only.
    if lld && matches!(output, b".ctors" | b".dtors") && range.start != 0 {
        return;
    }
    let mut inputs = FxHashMap::default();
    let mut contribs = Vec::with_capacity(range.len());
    for item in &plan.items[range.clone()] {
        let ScriptItem::Input { section, .. } = item else { return };
        contribs.push((*section, init_priority(input_name(files, *section), output, lld)));
        inputs.insert(*section, item.clone());
    }
    sort_inits(files, (lld, sort_names), output, &mut contribs);
    for (item, (section, _)) in plan.items[range].iter_mut().zip(contribs) {
        *item = inputs.remove(&section).expect("each input is listed once");
    }
}

fn sort_inits(
    files: &[FileRef],
    (lld, sort_names): (bool, bool),
    output: &[u8],
    contribs: &mut [(InputSectionId, InitPriority)],
) {
    if lld {
        contribs.sort_by_key(|&(_, prio)| prio);
        if matches!(output, b".ctors" | b".dtors") {
            let mut ranks = vec![u8::MAX; files.len()];
            let mut boundaries = false;
            for &(section, _) in contribs.iter() {
                let rank = &mut ranks[section.file().index()];
                if *rank == u8::MAX {
                    *rank = bald_layout_default_names::lld_crt_rank(files[section.file().index()].name);
                }
                boundaries |= *rank != 1;
            }
            if boundaries {
                contribs.sort_by_key(|&(section, _)| ranks[section.file().index()]);
            }
        }
        return;
    }
    let names = |a, b| input_name(files, a).cmp(input_name(files, b));
    // GNU ld's tree is slow if the inputs come in order. It decides only if
    // the numbers do not rise with the names.
    let default = |priority| priority == InitPriority::GNU_DEFAULT;
    if contribs.iter().any(|&(_, priority)| priority.gnu_compare(priority).is_none())
        && bald_layout_script_input_order::is_total(
            SortKind::ByInitPriority,
            contribs.iter().filter(|&&(_, priority)| !default(priority)).map(|&(id, _)| input_name(files, id)),
        )
    {
        contribs.sort_by(|&(a, pa), &(b, pb)| {
            let by_name = sort_names || !default(pa) || !default(pb);
            let order = default(pa).cmp(&default(pb));
            order.then_with(|| if by_name { names(a, b) } else { std::cmp::Ordering::Equal }).then_with(|| a.cmp(&b))
        });
        return;
    }
    sort_gnu_inits(sort_names, contribs, names);
}
pub fn sort_small_data(
    files: &[FileRef],
    deletions: &Deletions,
    outputs: &mut OutSecs,
    placements: &mut [&mut [Placement]],
) -> Result<()> {
    if !files.first().is_some_and(|file| {
        matches!(
            file.e_machine,
            bald_elf_types::EM_RISCV
                | bald_elf_types::EM_PPC
                | bald_elf_types::EM_PPC64
                | bald_elf_types::EM_LOONGARCH
                | bald_elf_types::EM_SH
        )
    }) {
        return Ok(());
    }
    let Some(&id) = outputs.by_name.get(b".sdata".as_slice()) else {
        return Ok(());
    };
    let mut inputs = Vec::new();
    for (fi, file) in files.iter().enumerate() {
        for (si, placement) in placements[fi].iter().enumerate() {
            if placement.out_sec.output_section() == Some(id) {
                let name = file.section_name(&file.sections[si]);
                inputs.push((
                    !(name.starts_with(b".srodata")
                        || name.starts_with(b".sdata2")
                        || name.starts_with(b".gnu.linkonce.s2.")),
                    InputSectionId::from_usize_unchecked(fi, si),
                ));
            }
        }
    }
    if inputs.is_empty() {
        return Ok(());
    }
    inputs.sort_by_key(|&(ordinary, section)| (ordinary, section));
    let inputs: Vec<_> = inputs.into_iter().map(|(_, section)| section).collect();
    lay_out(files, deletions, placements, &mut outputs.secs[id], &inputs)
}
#[expect(clippy::too_many_arguments, reason = "the placement state and the Par its pass runs on")]
pub fn apply_section_ordering(
    par: &bald_par::Par,
    files: &[FileRef],
    (relocatable, base): (bool, Option<&bald_script_sections::Sections>),
    (lines, fragment): (&[Vec<u8>], Option<&bald_script_sections::Sections>),
    deletions: &Deletions,
    outsecs: &mut OutSecs,
    placements: &mut [&mut [Placement]],
    incremental: bool,
) -> Result<()> {
    if !relocatable && let Some(fragment) = fragment {
        return section_order::fragment(par, files, fragment, deletions, outsecs, placements, incremental, base);
    }
    if lines.is_empty() || relocatable || base.is_some() {
        return Ok(());
    }
    let ranks = section_order::Ranks::new(lines);
    let mut wanted: Vec<(usize, InputSectionId)> = Vec::new();
    for (file_index, file) in files.iter().enumerate() {
        for (section, placement) in placements[file_index].iter().enumerate() {
            if placement.out_sec.output_section().is_none() {
                continue;
            }
            let name = file.section_name(&file.sections[section]);
            let line = ranks.get(name);
            if let Some(line) = line {
                wanted.push((line, InputSectionId::from_usize_unchecked(file_index, section)));
            }
        }
    }
    wanted.sort_by_key(|&(line, _)| line);
    let wanted: Vec<InputSectionId> = wanted.into_iter().map(|(_, section)| section).collect();
    bald_layout_bin_order::place_last(
        par,
        &wanted,
        files,
        deletions,
        &mut placements[..],
        &mut outsecs.secs,
        incremental,
    )
}
/// Symbol lists and call-graph profiles rank the same input sections.
pub struct CodeOrder<'a, 'link> {
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
    pub output_transaction: &'a bald_output_io::OutputTransaction,
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub resolution: &'a Resolution<'link>,
    pub relocatable: bool,
    pub scripted: bool,
    pub lld: bool,
    pub folded: &'a FxHashMap<InputSectionId, InputSectionId>,
    pub deletions: &'a Deletions,
    pub incremental: bool,
    pub symbol_order: &'a bald_symbol_list::SymbolList,
    pub warn_missing: bool,
    pub profile_sort: CallGraphProfileSort,
    pub text_edges: &'a [NamedCallGraphEdge],
    pub print_order: Option<&'a bald_call_graph_types::SymbolOrderReport<'a>>,
}

impl CodeOrder<'_, '_> {
    pub fn symbols(&self, par: &bald_par::Par, placements: &[&mut [Placement]]) -> Vec<InputSectionId> {
        bald_symbol_order::collect(
            par,
            self.diagnostics,
            self.files,
            self.resolution,
            (self.lld, self.dsos, placements),
            self.symbol_order,
            self.folded,
            self.warn_missing,
        )
    }

    fn plans<'p>(&self, plans: &'p mut [ScriptSecPlan]) -> Option<&'p mut [ScriptSecPlan]> {
        let plans = if self.lld { plans } else { &mut [] };
        (!self.relocatable && (!self.scripted || !plans.is_empty())).then_some(plans)
    }

    pub fn apply_symbols(
        &self,
        par: &bald_par::Par,
        plans: &mut [ScriptSecPlan],
        outsecs: &mut OutSecs,
        placements: &mut [&mut [Placement]],
    ) -> Result<()> {
        if !self.symbol_order.is_empty()
            && let Some(plans) = self.plans(plans)
        {
            let Self { files, deletions, incremental, .. } = *self;
            let wanted = self.symbols(par, placements);
            place_ranked(par, &wanted, plans, files, deletions, placements, &mut outsecs.secs, incremental)?;
            if self.lld && !self.scripted {
                bald_layout_bin_order::place_arrays(
                    par,
                    &wanted,
                    files,
                    deletions,
                    placements,
                    &mut outsecs.secs,
                    incremental,
                )?;
            }
        }
        Ok(())
    }

    pub fn apply_call_graph(
        &self,
        par: &bald_par::Par,
        plans: &mut [ScriptSecPlan],
        mut prefix: Vec<InputSectionId>,
        outsecs: &mut OutSecs,
        placements: &mut [&mut [Placement]],
    ) -> Result<()> {
        let Some(plans) = self.plans(plans) else { return Ok(()) };
        let Self { files, resolution, deletions, incremental, text_edges, profile_sort, .. } = *self;
        let object_profiles = text_edges.is_empty();
        let any_profile =
            profile_sort.enabled() && object_profiles && files.iter().any(|f| f.section_features.has_cg_profile());
        let profile_work = profile_sort.enabled() && (any_profile || !text_edges.is_empty());
        if !profile_work && prefix.is_empty() {
            return Ok(());
        }
        let prefix_len = prefix.len();
        let prefix_set: FxHashSet<_> =
            if profile_work { prefix.iter().copied().collect() } else { FxHashSet::default() };
        let mut order = Vec::new();
        if profile_work {
            let edges = collect_call_graph(
                par,
                self.diagnostics,
                files,
                resolution,
                object_profiles,
                (text_edges, self.warn_missing.then_some(self.dsos)),
                self.folded,
                placements,
            )?;
            let covered = !prefix.is_empty()
                && self.print_order.is_none()
                && edges.iter().all(|edge| prefix_set.contains(&edge.from) && prefix_set.contains(&edge.to));
            if !edges.is_empty() && !covered {
                if edges.len() > u32::MAX as usize / 2 {
                    return Err(bald_error::unsupported("call graph has too many edges for u32 node IDs"));
                }
                let mut index: FxHashMap<InputSectionId, cgsort::NodeId> = FxHashMap::default();
                let mut nodes: Vec<InputSectionId> = Vec::new();
                let mut sizes: Vec<u64> = Vec::new();
                // Two nodes per edge at most, so the bound above keeps every index in u32.
                let mut node_of =
                    |sec: InputSectionId, index: &mut FxHashMap<InputSectionId, cgsort::NodeId>| -> cgsort::NodeId {
                        *index.entry(sec).or_insert_with(|| {
                            let id = cgsort::NodeId::new(nodes.len() as u32);
                            nodes.push(sec);
                            let (size, _) = files[sec.file().index()].section_geometry(sec.section().index());
                            sizes.push(size);
                            id
                        })
                    };
                let mut graph: Vec<cgsort::Edge> = Vec::with_capacity(edges.len());
                for edge in &edges {
                    let from = node_of(edge.from, &mut index);
                    let to = node_of(edge.to, &mut index);
                    graph.push(cgsort::Edge::new(from, to, edge.weight));
                }
                let node_order = match profile_sort {
                    CallGraphProfileSort::Cdsort => cgsort::cdsort::sort(&sizes, &graph),
                    CallGraphProfileSort::None | CallGraphProfileSort::Hfsort => cgsort::c3::sort(&sizes, &graph),
                };
                let graph_order: Vec<InputSectionId> = node_order.into_iter().map(|node| nodes[node.index()]).collect();
                if let Some(report) = self.print_order {
                    write_symbol_order(par, report, self.output_transaction, &graph_order, files, resolution)?;
                }
                order = graph_order;
            }
        }
        if !prefix.is_empty() {
            prefix.reserve_exact(order.len());
            prefix.extend(order.into_iter().filter(|section| !prefix_set.contains(section)));
            order = prefix;
        }
        if !order.is_empty() {
            place_ranked(par, &order, plans, files, deletions, &mut placements[..], &mut outsecs.secs, incremental)?;
        }
        if prefix_len != 0 {
            bald_layout_bin_order::place_arrays(
                par,
                &order[..prefix_len],
                files,
                deletions,
                placements,
                &mut outsecs.secs,
                incremental,
            )?;
        }
        Ok(())
    }
}
#[expect(clippy::too_many_arguments, reason = "section ordering keeps phase state and independent policies explicit")]
pub fn apply_section_order(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[FileRef],
    relocatable: bool,
    scripted: bool,
    section_order: &bald_args_elf::SectionOrder,
    deletions: &Deletions,
    outsecs: &mut OutSecs,
    placements: &mut [&mut [Placement]],
    incremental: bool,
) -> Result<()> {
    let sort =
        matches!(section_order, bald_args_elf::SectionOrder::SortByName | bald_args_elf::SectionOrder::SortByAlignment);
    if *section_order != bald_args_elf::SectionOrder::Input && !relocatable {
        if scripted && sort {
        } else if scripted {
            diagnostics.warn(format_args!(
                "--reverse-sections/--shuffle-sections: the script's order governs, leaving it alone"
            ));
        } else {
            let fixed = |name: &[u8]| {
                matches!(
                    name,
                    b".init_array"
                        | b".fini_array"
                        | b".preinit_array"
                        | b".ctors"
                        | b".dtors"
                        | b".eh_frame"
                        | b".init"
                        | b".fini"
                )
            };
            let mut members: FxHashMap<OutputSectionId, Vec<(u64, InputSectionId)>> = FxHashMap::default();
            for (output, offset, input) in bald_layout_bin_order::placed_inputs(placements) {
                let section = &outsecs.secs[output];
                if !fixed(&section.name)
                    && (!sort || section.script_index().is_none() && gnu_text::listed(&section.name))
                {
                    members.entry(output).or_default().push((offset, input));
                }
            }
            let mut secs: Vec<OutputSectionId> = members.keys().copied().collect();
            secs.sort_unstable();
            for output_section in secs {
                let mut list = members.remove(&output_section).unwrap();
                list.sort_unstable();
                match section_order {
                    bald_args_elf::SectionOrder::Reverse => list.reverse(),
                    &bald_args_elf::SectionOrder::Shuffle(seed) => {
                        shuffle(&mut list, seed, &outsecs.secs[output_section].name);
                    }
                    bald_args_elf::SectionOrder::ShuffleMatching(rules) => {
                        for (glob, seed) in rules.iter() {
                            let (glob, seed) = (bald_symbol_pattern::Pattern::parse(glob), *seed);
                            let places: Vec<usize> = (0..list.len())
                                .filter(|&at| {
                                    let section = list[at].1;
                                    let file = &files[section.file().index()];
                                    let header = &file.sections[section.section().index()];
                                    glob.matches(file.section_name(header))
                                })
                                .collect();
                            let mut matched: Vec<_> = places.iter().map(|&at| list[at]).collect();
                            if seed == u64::MAX {
                                matched.reverse();
                            } else {
                                shuffle(&mut matched, seed, &outsecs.secs[output_section].name);
                            }
                            for (&at, section) in places.iter().zip(matched) {
                                list[at] = section;
                            }
                        }
                    }
                    bald_args_elf::SectionOrder::SortByName => {
                        let text = outsecs.secs[output_section].name.as_ref() == b".text";
                        gnu_text::sort_by_name(par, files, &mut list, |name| {
                            (if text { gnu_text::group(name) } else { 0 }, name)
                        });
                    }
                    bald_args_elf::SectionOrder::SortByAlignment => list.sort_by_key(|&(_, s)| {
                        let file = &files[s.file().index()];
                        let section = &file.sections[s.section().index()];
                        let group = if outsecs.secs[output_section].name.as_ref() == b".text" {
                            gnu_text::group(file.section_name(section))
                        } else {
                            0
                        };
                        (group, std::cmp::Reverse(section.sh_addralign))
                    }),
                    bald_args_elf::SectionOrder::Input => {}
                }
                lay_out_reordered(
                    par,
                    files,
                    deletions,
                    placements,
                    &mut outsecs.secs[output_section],
                    &list,
                    incremental,
                )?;
            }
        }
    }
    Ok(())
}
#[expect(clippy::wildcard_enum_match_arm)]
#[expect(clippy::too_many_arguments, reason = "Independent layout phase inputs and the Par they run with")]
pub fn apply_link_order(
    par: &bald_par::Par,
    files: &[FileRef],
    deletions: &Deletions,
    (link_order_inputs, plans): (&[InputSectionId], &mut [ScriptSecPlan]),
    outsecs: &mut [OutputSection],
    placements: &mut [&mut [Placement]],
    (incremental, lld, defer_mixed): (bool, bool, bool),
    addresses: Option<&[Place]>,
) -> Result<Vec<LinkOrderTarget>> {
    let mut link_order_targets: Vec<LinkOrderTarget> = Vec::new();
    if !link_order_inputs.is_empty() {
        let outputs: Vec<Option<OutputSectionId>> = par
            .iter(link_order_inputs)
            .map(|section| placements[section.file().index()][section.section().index()].out_sec.output_section())
            .collect();
        // A partial link has one of these outputs for each section described.
        let mut slot = vec![u32::MAX; outsecs.len()];
        let mut outs: Vec<OutputSectionId> = Vec::new();
        for &output in outputs.iter().flatten() {
            if std::mem::replace(&mut slot[output.index()], 0) == u32::MAX {
                outs.push(output);
            }
        }
        outs.sort_unstable();
        // Few outputs, each with many inputs, group in parallel, keeping input order.
        let mut by_out: FxHashMap<OutputSectionId, Vec<InputSectionId>> = if outs.len() <= 8 {
            (outs.iter())
                .map(|&out| {
                    let inputs = (par.iter(link_order_inputs).zip(&outputs))
                        .filter(|(_, output)| **output == Some(out))
                        .map(|(&section, _)| section)
                        .collect();
                    (out, inputs)
                })
                .collect()
        } else {
            let mut by_out: FxHashMap<OutputSectionId, Vec<InputSectionId>> = FxHashMap::default();
            for (&section, output) in link_order_inputs.iter().zip(&outputs) {
                if let Some(output) = *output {
                    by_out.entry(output).or_default().push(section);
                }
            }
            by_out
        };
        for (i, out) in outs.iter().enumerate() {
            slot[out.index()] = i as u32;
        }
        let slots = |file: &[Placement], count: &mut dyn FnMut(usize)| {
            for p in file {
                if let Some(output_section) = p.out_sec.output_section()
                    && let Some(&i) = slot.get(output_section.index())
                    && i != u32::MAX
                {
                    count(i as usize);
                }
            }
        };
        // Files share the counters of many outputs, and add up those of a few.
        let counts: Vec<usize> = if outs.len() > 256 {
            use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
            let counts: Vec<_> = outs.iter().map(|_| AtomicUsize::new(0)).collect();
            par.iter(&*placements).for_each(|file| {
                slots(file, &mut |i| {
                    counts[i].fetch_add(1, Relaxed);
                });
            });
            counts.into_iter().map(AtomicUsize::into_inner).collect()
        } else {
            par.iter(&*placements)
                .map(|file| {
                    let mut counts = vec![0usize; outs.len()];
                    slots(file, &mut |i| counts[i] += 1);
                    counts
                })
                .reduce(
                    || vec![0usize; outs.len()],
                    |mut a, b| {
                        a.iter_mut().zip(b).for_each(|(a, b)| *a += b);
                        a
                    },
                )
        };
        // Outputs that hold other inputs too need all of them, in input order.
        let mut mixed_outputs: FxHashMap<OutputSectionId, Vec<InputSectionId>> = (outs.iter().zip(counts))
            .filter(|&(out, total)| total != by_out[out].len())
            .map(|(&out, total)| (out, Vec::with_capacity(total)))
            .collect();
        if !mixed_outputs.is_empty() {
            for (output, _, input) in bald_layout_bin_order::placed_inputs(placements) {
                if slot.get(output.index()).is_some_and(|&slot| slot != u32::MAX)
                    && let Some(inputs) = mixed_outputs.get_mut(&output)
                {
                    inputs.push(input);
                }
            }
        }
        let planned: FxHashMap<InputSectionId, u64> = (plans.iter()).flat_map(ScriptSecPlan::input_positions).collect();
        for out_idx in outs {
            let linked = by_out.remove(&out_idx).unwrap();
            let contribs = mixed_outputs.remove(&out_idx).unwrap_or(linked);
            let target_of = |section: InputSectionId| -> Option<(OutputSectionId, u64)> {
                let obj = &files[section.file().index()];
                let header = &obj.sections[section.section().index()];
                if header.sh_flags & bald_elf_types::SHF_LINK_ORDER == 0 || header.sh_link == 0 {
                    return None;
                }
                let link = header.sh_link as usize;
                let p = placements[section.file().index()].get(link)?;
                let target = InputSectionId::from_usize_unchecked(section.file().index(), link);
                let offset = planned.get(&target).copied().unwrap_or(p.offset);
                p.out_sec.output_section().map(|section| (section, offset))
            };
            if lld
                && defer_mixed
                && addresses.is_none()
                && outsecs[out_idx].sh_type != 0x7000_0001
                && contribs.len() > 1
            {
                let mut first = None;
                let mut mixed = false;
                let n = contribs.len();
                for index in [0, 1, n / 3, n / 2, n / 3 * 2, n - 2, n - 1] {
                    if let Some((target, _)) = target_of(contribs[index]) {
                        if let Some(first) = first {
                            mixed |= target != first;
                        } else {
                            first = Some(target);
                        }
                    }
                }
                if mixed {
                    link_order_targets.push(LinkOrderTarget { section: out_idx, target: out_idx });
                    link_order_targets.push(LinkOrderTarget { section: out_idx, target: first.unwrap() });
                    continue;
                }
            }
            let mut linked: Vec<Linked> = par
                .iter(&contribs)
                .map(|&input| {
                    let target = target_of(input);
                    let (section, offset) = target.unwrap_or((OutputSectionId::from_u32(0), 0));
                    Linked { last: target.is_none() == lld, rank: 0, offset, input, target: section }
                })
                .collect();
            let describes = |row: &&Linked| row.last != lld;
            let mut targets = linked.iter().filter(describes).map(|row| row.target);
            let target_sec = targets.next();
            let mixed = target_sec.is_some_and(|first| targets.any(|t| t != first));
            const SHT_ARM_EXIDX: u32 = 0x7000_0001;
            let exidx = outsecs[out_idx].sh_type == SHT_ARM_EXIDX;
            if mixed && !exidx && addresses.is_none() {
                link_order_targets.push(LinkOrderTarget { section: out_idx, target: out_idx });
            }
            let by_rank = mixed && !lld && plans.is_empty();
            par.iter_mut(&mut linked).for_each(|row| {
                if let Some(places) = addresses {
                    // An input that describes nothing has no address either.
                    if row.last != lld {
                        (row.rank, row.offset) = places[row.target.index()].key(lld, row.offset);
                    }
                } else if by_rank {
                    let s = &outsecs[row.target];
                    let rank = bald_layout_script_order::rank::section_rank(&s.name, s.flags, s.sh_type);
                    row.rank = (u64::from(rank) << 32) | u64::from(row.target.get());
                } else {
                    row.rank = u64::from(row.target.get());
                }
            });
            sort_linked(par, &mut linked);
            if let Some(target) = if lld { linked.iter().find(describes).map(|row| row.target) } else { target_sec } {
                link_order_targets.push(LinkOrderTarget { section: out_idx, target });
            }
            if let Some(plan) = plans.iter_mut().find(|p| p.out_sec == out_idx) {
                let ranks: FxHashMap<_, _> = linked.iter().enumerate().map(|(rank, row)| (row.input, rank)).collect();
                for group in &mut plan.order_groups {
                    reorder_inputs(&mut plan.items[group.range_mut().clone()], |items| {
                        items.sort_by_key(|item| match item {
                            ScriptItem::Input { section, .. } => ranks.get(section).copied().unwrap_or(usize::MAX),
                            _ => usize::MAX,
                        });
                    });
                }
            }
            let output_name = &outsecs[out_idx].name;
            let mut geometry: Vec<(u64, u64)> = par
                .iter(&linked)
                .map(|&Linked { input: section, .. }| {
                    let file = &files[section.file().index()];
                    let (size, align) = file.section_geometry(section.section().index());
                    let size = size - deletions.total(section);
                    let header = &file.sections[section.section().index()];
                    let advance = if incremental {
                        slot_advance(header.sh_type, header.sh_flags, output_name, size)
                    } else {
                        size
                    };
                    (advance, align)
                })
                .collect();
            let size = bald_layout_bin_order::assign(&mut geometry, output_name)?;
            let mut offsets: Vec<(InputSectionId, u64)> =
                linked.iter().zip(geometry).map(|(row, (offset, _))| (row.input, offset)).collect();
            // Store the offsets, many of them file by file in parallel.
            if offsets.len() < 4096 {
                bald_layout_bin_order::store(&mut *placements, offsets.into_iter());
                outsecs[out_idx].size = size;
                continue;
            }
            par.sort_unstable_by_key(&mut offsets, |&(section, _)| (section.file().index(), section.section().index()));
            par.iter_mut(&mut *placements).enumerate().for_each(|(file, rows)| {
                let start = offsets.partition_point(|(section, _)| section.file().index() < file);
                let end = start + offsets[start..].partition_point(|(section, _)| section.file().index() == file);
                for &(section, offset) in &offsets[start..end] {
                    rows[section.section().index()].offset = offset;
                }
            });
            outsecs[out_idx].size = size;
        }
    }
    Ok(link_order_targets)
}
/// An output section's shuffled order follows from the seed, its name and
/// how many sections it has, and from nothing else in the link: an edit to
/// another object leaves it as it was, as a patch of the image does.
fn shuffle<T>(list: &mut [T], seed: u64, output_section: &[u8]) {
    let named = output_section
        .iter()
        .fold(0xcbf2_9ce4_8422_2325u64, |hash, &byte| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3));
    for i in (1..list.len()).rev() {
        let j = (splitmix64(seed ^ named ^ (i as u64).wrapping_mul(0x9E37)) % (i as u64 + 1)) as usize;
        list.swap(i, j);
    }
}
pub fn link_order_inputs(files: &[FileRef]) -> Vec<InputSectionId> {
    files
        .iter()
        .enumerate()
        .flat_map(|(fi, file)| {
            file.sections
                .iter()
                .enumerate()
                .filter(|(_, header)| header.sh_flags & bald_elf_types::SHF_LINK_ORDER != 0)
                .map(move |(si, _)| InputSectionId::from_usize_unchecked(fi, si))
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "the placement state and the Par its passes run on")]
fn place_ranked(
    par: &bald_par::Par,
    wanted: &[InputSectionId],
    plans: &mut [ScriptSecPlan],
    files: &[FileRef],
    deletions: &Deletions,
    placements: &mut [&mut [Placement]],
    outsecs: &mut [bald_layout_merge_types::OutputSection],
    incremental: bool,
) -> Result<()> {
    if plans.is_empty() {
        place_first(par, wanted, files, deletions, placements, outsecs, incremental)?;
        return Ok(());
    }
    let ranks = wanted.iter().copied().enumerate().map(|(rank, id)| (id, rank)).collect();
    let link_order_inputs = link_order_inputs(files);
    bald_layout_bin_script::order_profile_inputs(files, &link_order_inputs, plans, &ranks, |id| {
        let file = files[id.file().index()];
        !matches!(file.section_name(&file.sections[id.section().index()]), b".init" | b".fini")
    })?;
    let orphans = bald_layout_bin_order::ranked_orphans(wanted, placements, plans.iter().map(|plan| plan.out_sec));
    place_first(par, &orphans, files, deletions, placements, outsecs, incremental)
}
/// An all-input group can be ordered in place. In a mixed group, keep
/// assignments, alignment and synthetic items at their original positions.
fn reorder_inputs(items: &mut [ScriptItem], order: impl FnOnce(&mut [ScriptItem])) {
    if items.iter().all(|item| matches!(item, ScriptItem::Input { .. })) {
        order(items);
    } else {
        reorder_matching(items, |_| true, order);
    }
}

fn reorder_matching(
    items: &mut [ScriptItem],
    include: impl Fn(InputSectionId) -> bool,
    order: impl FnOnce(&mut [ScriptItem]),
) {
    let positions: Vec<_> = items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| {
            let ScriptItem::Input { section, .. } = item else { return None };
            include(*section).then_some(index)
        })
        .collect();
    if positions.len() < 2 {
        return;
    }
    let mut selected: Vec<_> = positions.iter().map(|&index| items[index].clone()).collect();
    order(&mut selected);
    for (index, item) in positions.into_iter().zip(selected) {
        items[index] = item;
    }
}

fn shuffle_plans(
    files: &[FileRef],
    plans: &mut [ScriptSecPlan],
    order: &bald_args_elf::SectionOrder,
    outsecs: &OutSecs,
) {
    for plan in plans {
        // Each is one function, which crti.o starts and crtn.o ends.
        if matches!(outsecs.secs[plan.out_sec].name.as_ref(), b".init" | b".fini") {
            continue;
        }
        for group in &plan.order_groups {
            let bald_layout_script_types::ScriptOrderGroup::Unsorted(range) = group else { continue };
            let items = &mut plan.items[range.clone()];
            match order {
                bald_args_elf::SectionOrder::Reverse => reorder_inputs(items, <[_]>::reverse),
                bald_args_elf::SectionOrder::Shuffle(seed) => {
                    reorder_inputs(items, |selected| shuffle(selected, *seed, &outsecs.secs[plan.out_sec].name));
                }
                bald_args_elf::SectionOrder::ShuffleMatching(rules) => {
                    for (pattern, seed) in rules.iter() {
                        let pattern = bald_symbol_pattern::Pattern::parse(pattern);
                        reorder_matching(
                            items,
                            |section| {
                                let file = files[section.file().index()];
                                pattern.matches(file.section_name(&file.sections[section.section().index()]))
                            },
                            |selected| {
                                if *seed == u64::MAX {
                                    selected.reverse();
                                } else {
                                    shuffle(selected, *seed, &outsecs.secs[plan.out_sec].name);
                                }
                            },
                        );
                    }
                }
                bald_args_elf::SectionOrder::Input
                | bald_args_elf::SectionOrder::SortByName
                | bald_args_elf::SectionOrder::SortByAlignment => {}
            }
        }
    }
}
pub fn shuffle_before_ordering(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[FileRef],
    (lld, relocatable, scripted, incremental): (bool, bool, bool, bool),
    order: &bald_args_elf::SectionOrder,
    deletions: &Deletions,
    (outsecs, placements, plans): (&mut OutSecs, &mut [&mut [Placement]], &mut [ScriptSecPlan]),
) -> Result<bool> {
    let early = lld
        && matches!(
            order,
            bald_args_elf::SectionOrder::Reverse
                | bald_args_elf::SectionOrder::Shuffle(_)
                | bald_args_elf::SectionOrder::ShuffleMatching(_)
        );
    if early && !relocatable {
        if scripted {
            shuffle_plans(files, plans, order, outsecs);
        } else {
            apply_section_order(
                par,
                diagnostics,
                files,
                false,
                false,
                order,
                deletions,
                outsecs,
                placements,
                incremental,
            )?;
        }
    }
    Ok(early)
}

#[cfg(test)]
mod tests {
    use super::{InputSectionId, ScriptItem, reorder_inputs, reorder_matching};

    #[test]
    fn ordering_changes_only_selected_inputs_in_a_script_group() {
        for mask in 0u32..256 {
            let mut items: Vec<_> = (0..8)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        ScriptItem::Align(1 << i)
                    } else {
                        ScriptItem::Input {
                            section: InputSectionId::from_u32(0, i),
                            align: 1,
                            advance: u64::from(i),
                            sh_type: 1,
                            merge: false,
                            scripted: true,
                        }
                    }
                })
                .collect();
            let mut ids: Vec<_> = (0..8).filter(|i| mask & (1 << i) != 0).rev().collect();
            reorder_inputs(&mut items, <[_]>::reverse);
            let mut even = ids.iter().rev().copied().filter(|id| id % 2 == 0).collect::<Vec<_>>().into_iter();
            for id in &mut ids {
                if *id % 2 == 0 {
                    *id = even.next().unwrap();
                }
            }
            reorder_matching(&mut items, |id| id.section().index().is_multiple_of(2), <[_]>::reverse);
            let mut ids = ids.into_iter();
            for (at, item) in items.iter().enumerate() {
                if mask & (1 << at) == 0 {
                    assert!(matches!(item, ScriptItem::Align(align) if *align == 1 << at));
                } else {
                    let Some(index) = ids.next() else { panic!("missing input") };
                    assert!(matches!(item, ScriptItem::Input { section, advance, .. }
                        if section.section().index() == index && *advance == index as u64));
                }
            }
        }
    }
}
