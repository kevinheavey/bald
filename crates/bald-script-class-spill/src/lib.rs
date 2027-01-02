//! Monotonic section-class spilling after a complete provisional address walk.
#![forbid(clippy::pub_use)]
use bald_layout_bin_order::Place;
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::Placements;
use bald_layout_script_replay::replay_script_section;
use bald_layout_script_types::{MemoryRegionUsage, ScriptItem, ScriptSecPlan};
use bald_script_class_spill_types::{ClassMember, ClassSpill};
use bald_script_sections::{Command, InputSpecId, Sections};
use rustc_hash::FxHashMap;

/// How many walks can spill. Each spill moves an input one output on: a class
/// list without repeats settles within this.
pub fn budget(script: &Sections, plans: &[ScriptSecPlan]) -> usize {
    let members: usize = plans.iter().map(|plan| plan.items.iter().filter(|item| member(item).is_some()).count()).sum();
    let longest = script.classes.iter().flat_map(|classes| classes.values()).map(|class| class.outputs.len()).max();
    members.saturating_mul(longest.unwrap_or(0)).saturating_add(1)
}

/// ld.lld's `spillSections`: each output whose VMA or LMA region overflowed,
/// last first, moves its class members to their next reference, last
/// first, until its size no longer overflows either region. The next walk
/// measures the result; a member still overflowing moves on after it. Each
/// move joins `spills`, for `replay`.
pub fn spill(
    script: &Sections,
    regions: &[MemoryRegionUsage],
    sections: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    placements: &mut [Placements],
    spills: &mut Vec<ClassSpill>,
) -> bool {
    let Some(classes) = script.classes.as_deref() else {
        return false;
    };
    // What each region still overflows by, shared by every output in it.
    let mut excess: Vec<u64> = regions.iter().map(|r| r.used.saturating_sub(r.length)).collect();
    let region = |name: Option<&bald_script_name::Name>| {
        name.and_then(|name| regions.iter().position(|r| r.name == script.region_of(name.as_bytes())))
    };
    let mut spilled = false;
    for description in script.commands().iter().rev().filter_map(Command::output) {
        let (vma, lma) = (region(description.region.as_ref()), region(description.lma_region.as_ref()));
        let over = |excess: &[u64]| vma.is_some_and(|r| excess[r] != 0) || lma.is_some_and(|r| excess[r] != 0);
        if !over(&excess) {
            continue;
        }
        let plan_of = |name: &[u8]| plans.iter().position(|p| sections[p.out_sec].name.as_ref() == name);
        let Some(source) = plan_of(description.name.as_bytes()) else {
            continue;
        };
        // (item, class selector, next output's plan) for each member here.
        let mut members = Vec::new();
        let mut active = None;
        for (index, item) in plans[source].items.iter().enumerate() {
            if let ScriptItem::ClassSlot { rank, end } = item {
                active = (!end).then_some(*rank).and_then(|rank| {
                    let class = classes.values().find(|class| class.inputs.iter().any(|spec| spec.rank == rank))?;
                    let at = class.outputs.iter().position(|output| *output == description.name)?;
                    let next = class.outputs[at..].iter().find(|output| **output != description.name)?;
                    Some((rank, plan_of(next.as_bytes())?))
                });
            } else if let Some((rank, target)) = active
                // Merged contents are one section, which moves whole.
                && let ScriptItem::Input { advance: size, .. } | ScriptItem::Merged { size, .. } = item
            {
                members.push((index, rank, target, *size));
            }
        }
        let mut moved = Vec::new();
        for (index, rank, target, advance) in members.into_iter().rev() {
            if !over(&excess) {
                break;
            }
            for r in vma.into_iter().chain(lma) {
                excess[r] = excess[r].saturating_sub(advance);
            }
            moved.push((index, rank, target));
        }
        spills.extend(moved.iter().map(|&(index, rank, target)| ClassSpill {
            member: member(&plans[source].items[index]).expect("class spill member"),
            rank,
            source: plans[source].out_sec,
            target: plans[target].out_sec,
        }));
        spilled |= !moved.is_empty();
        move_members(source, &moved, sections, plans, placements);
    }
    spilled
}

fn member(item: &ScriptItem) -> Option<ClassMember> {
    if let ScriptItem::Input { section, .. } = *item {
        Some(ClassMember::Input(section))
    } else if let ScriptItem::Merged { block, .. } = *item {
        Some(ClassMember::Merged(block))
    } else {
        None
    }
}

/// Move items of the plan `source`, each (index, rank, target): in front of
/// the members the class reference `rank` of the plan `target` holds, those
/// moved before it included.
fn move_members(
    source: usize,
    moved: &[(usize, InputSpecId, usize)],
    sections: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    placements: &mut [Placements],
) {
    if moved.is_empty() {
        return;
    }
    for run in moved.chunk_by(|a, b| (a.1, a.2) == (b.1, b.2)) {
        let (_, rank, target) = run[0];
        let items: Vec<_> = run.iter().rev().map(|&(index, ..)| plans[source].items[index].clone()).collect();
        for item in &items {
            if let ScriptItem::Input { section, .. } = item {
                let row = &mut placements[section.file().index()];
                let index = section.section().index();
                row.set(
                    index,
                    bald_layout_placement::Placement { out_sec: plans[target].out_sec.into(), ..row.at(index) },
                );
            } else {
                sections[plans[target].out_sec].inputs.add_merged();
            }
        }
        let slot =
            |item: &ScriptItem| matches!(item, ScriptItem::ClassSlot { rank: slot, end: false } if *slot == rank);
        let at = plans[target].items.iter().position(slot).expect("class spill target selector") + 1;
        plans[target].items.splice(at..at, items);
        // Replay computes exact alignment and size on the next address walk.
        plans[target].order_groups.clear();
    }
    let mut stays = vec![true; plans[source].items.len()];
    moved.iter().for_each(|&(index, ..)| stays[index] = false);
    let mut stays = stays.into_iter();
    plans[source].items.retain(|_| stays.next().unwrap());
    plans[source].order_groups.clear();
}

/// Make an earlier layout's `spills` in `bin`, another binning of the same
/// inputs. Thunks and erratum stubs are planned on addresses the spills
/// settled: a binning must have each input in the same output before it
/// makes room for them. Spills already made are kept.
pub fn replay(spills: &[ClassSpill], bin: &mut Bin<'_>) -> anyhow::Result<()> {
    let spills = &spills[bin.class_spills.made.len()..];
    if spills.is_empty() {
        return Ok(());
    }
    let made = bald_layout_bin_script::linker_made(&bin.outsecs.secs);
    let plan_of = |plans: &[ScriptSecPlan], output: OutputSectionId| plans.iter().position(|p| p.out_sec == output);
    let mut outputs: Vec<_> = spills.iter().flat_map(|spill| [spill.source, spill.target]).collect();
    outputs.sort_unstable();
    outputs.dedup();
    let missing = || bald_error::internal("a repeated class spill names a missing output or member");
    // Contents that no plan lists stay after the replayed ones.
    let mut tails = Vec::with_capacity(outputs.len());
    for output in outputs {
        let plan = plan_of(&bin.script_plans, output).ok_or_else(missing)?;
        let listed = replay_script_section(&bin.script_plans[plan], 0, &made, &mut bin.placements, None)?.size;
        tails.push((plan, bin.outsecs.secs[output].size.saturating_sub(listed)));
    }
    for run in spills.chunk_by(|a, b| a.source == b.source) {
        let source = plan_of(&bin.script_plans, run[0].source).ok_or_else(missing)?;
        let items = bin.script_plans[source].items.iter().enumerate();
        let mut members: FxHashMap<_, _> = items.filter_map(|(index, item)| Some((member(item)?, index))).collect();
        let mut moved = Vec::with_capacity(run.len());
        for spill in run {
            let target = plan_of(&bin.script_plans, spill.target).ok_or_else(missing)?;
            moved.push((members.remove(&spill.member).ok_or_else(missing)?, spill.rank, target));
        }
        move_members(source, &moved, &mut bin.outsecs.secs, &mut bin.script_plans, &mut bin.placements);
    }
    for (plan, tail) in tails {
        let plan = &bin.script_plans[plan];
        let listed = replay_script_section(plan, 0, &made, &mut bin.placements, None)?.size;
        bin.outsecs.secs[plan.out_sec].size = listed + tail;
    }
    bin.class_spills.made.extend_from_slice(spills);
    Ok(())
}

/// After a spill moved linked sections, ld.lld sorts SHF_LINK_ORDER inputs
/// again by their links' new outputs, in address and then output order, and
/// links each such output to its new first target.
pub fn relink(
    par: &bald_par::Par,
    (files, deletions): (&[bald_input_types::FileRef], &bald_layout_placement::Deletions),
    order: &[OutputSectionId],
    sections: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    placements: &mut [Placements],
) -> anyhow::Result<Option<Vec<LinkOrderTarget>>> {
    let inputs = bald_layout_bin_ordering::link_order_inputs(files);
    if inputs.is_empty() {
        return Ok(None);
    }
    let mut rank = vec![usize::MAX; sections.len()];
    order.iter().enumerate().for_each(|(at, section)| rank[section.index()] = at);
    let mut keyed: Vec<_> = (0..sections.len()).map(|i| (sections[i].addr, rank[i], i)).collect();
    keyed.sort_unstable();
    let mut places = vec![Place { address: 0, rank: 0 }; keyed.len()];
    for (position, &(address, _, i)) in keyed.iter().enumerate() {
        places[i] = Place { address, rank: position as u64 };
    }
    bald_layout_bin_ordering::apply_link_order(
        par,
        files,
        deletions,
        (&inputs, plans),
        sections,
        placements,
        (false, true, false),
        Some(&places),
    )
    .map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_input_types::InputSectionId;

    /// Moves in runs leave what moving each item on its own does.
    #[test]
    fn moves_match_one_insertion_each() {
        let slot = |rank, end| ScriptItem::ClassSlot { rank: InputSpecId::from_u32(rank), end };
        let input = |id| ScriptItem::Input {
            section: InputSectionId::from_u32(0, id),
            align: 1,
            advance: 1,
            sh_type: 1,
            merge: false,
            scripted: true,
        };
        let plan = |out_sec, items| ScriptSecPlan {
            input_policy: 0,
            memory_eligible: true,
            zero_contents: false,
            address_sensitive: true,
            out_sec: OutputSectionId::from_u32(out_sec),
            subalign: None,
            items,
            order_groups: vec![],
        };
        let plans = [
            plan(0, (0..12).map(input).collect()),
            plan(1, vec![slot(0, false), input(20), slot(0, true), slot(1, false), slot(1, true)]),
            plan(2, vec![input(21), slot(1, false), input(22), slot(1, true)]),
        ];
        for moved in [
            vec![(11, 0, 1)],
            vec![(11, 0, 1), (9, 0, 1), (8, 0, 1), (3, 1, 1), (2, 1, 1)],
            vec![(11, 1, 2), (10, 0, 1), (9, 1, 2), (8, 1, 1), (0, 1, 2)],
            (0..12).rev().map(|index| (index, 1, 1 + index % 2)).collect(),
        ] {
            let moved: Vec<_> = moved.into_iter().map(|(at, rank, to)| (at, InputSpecId::from_u32(rank), to)).collect();
            let mut expected = plans.to_vec();
            for &(index, rank, target) in &moved {
                let item = expected[0].items.remove(index);
                let slot =
                    |item: &ScriptItem| matches!(item, ScriptItem::ClassSlot { rank: r, end: false } if *r == rank);
                let at = expected[target].items.iter().position(slot).unwrap() + 1;
                expected[target].items.insert(at, item);
            }
            let mut found = plans.to_vec();
            use bald_layout_placement::Placement;
            let values = [Placement { out_sec: OutputSectionId::from_u32(0).into(), offset: 0 }; 30];
            let mut rows = [Placements::from_values(&values)];
            move_members(0, &moved, &mut [], &mut found, &mut rows);
            assert_eq!(format!("{found:?}"), format!("{expected:?}"));
            for (index, _, target) in moved {
                assert_eq!(rows[0].target(index).output_section(), Some(plans[target].out_sec));
            }
        }
    }
}
