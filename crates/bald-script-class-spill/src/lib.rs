//! Monotonic section-class spilling after a complete provisional address walk.
#![forbid(clippy::pub_use)]
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::Placement;
use bald_layout_script_replay::replay_script_section;
use bald_layout_script_types::{MemoryRegionUsage, ScriptItem, ScriptSecPlan};
use bald_script_class_spill_types::{ClassMember, ClassSpill};
use bald_script_sections::{Command, InputSpecId, Sections};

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
    placements: &mut [&mut [Placement]],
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
        // Descending item indices: each insertion in front of the last keeps
        // the members' order at their next reference.
        for &(index, rank, target) in &moved {
            let member = member(&plans[source].items[index]).expect("class spill member");
            let outputs = (plans[source].out_sec, plans[target].out_sec);
            move_member((source, index), (target, rank), sections, plans, placements);
            spills.push(ClassSpill { member, rank, source: outputs.0, target: outputs.1 });
        }
        spilled |= !moved.is_empty();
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

/// Move the item at `index` of the plan `source` in front of the members the
/// class reference `rank` of the plan `target` holds.
fn move_member(
    (source, index): (usize, usize),
    (target, rank): (usize, InputSpecId),
    sections: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    placements: &mut [&mut [Placement]],
) {
    let item = plans[source].items.remove(index);
    if let ScriptItem::Input { section, .. } = &item {
        placements[section.file().index()][section.section().index()].out_sec = plans[target].out_sec.into();
    } else {
        sections[plans[target].out_sec].inputs.add_merged();
    }
    let slot = |item: &ScriptItem| matches!(item, ScriptItem::ClassSlot { rank: slot, end: false } if *slot == rank);
    let at = plans[target].items.iter().position(slot).expect("class spill target selector") + 1;
    plans[target].items.insert(at, item);
    // Replay computes exact alignment and size on the next address walk.
    plans[target].order_groups.clear();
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
    for spill in spills {
        let source = plan_of(&bin.script_plans, spill.source).ok_or_else(missing)?;
        let target = plan_of(&bin.script_plans, spill.target).ok_or_else(missing)?;
        let items = &bin.script_plans[source].items;
        // Spills take the last members first.
        let index = items.iter().rposition(|item| member(item) == Some(spill.member)).ok_or_else(missing)?;
        let (sections, plans) = (&mut bin.outsecs.secs, &mut bin.script_plans);
        move_member((source, index), (target, spill.rank), sections, plans, &mut bin.placements);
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
    placements: &mut [&mut [Placement]],
) -> anyhow::Result<Option<Vec<LinkOrderTarget>>> {
    let inputs = bald_layout_bin_ordering::link_order_inputs(files);
    if inputs.is_empty() {
        return Ok(None);
    }
    let mut rank = vec![usize::MAX; sections.len()];
    order.iter().enumerate().for_each(|(at, section)| rank[section.index()] = at);
    let mut keyed: Vec<_> = (0..sections.len()).map(|i| (sections[i].addr, rank[i], i)).collect();
    keyed.sort_unstable();
    let mut positions = vec![0; keyed.len()];
    keyed.iter().enumerate().for_each(|(position, &(_, _, i))| positions[i] = position as u64);
    bald_layout_bin_ordering::apply_link_order(
        par,
        files,
        deletions,
        (&inputs, plans),
        sections,
        placements,
        (false, true, false),
        Some(&positions),
    )
    .map(Some)
}
