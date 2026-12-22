//! Monotonic section-class spilling after a complete provisional address walk.
#![forbid(clippy::pub_use)]
use bald_layout_merge_types::{LinkOrderTarget, OutputSection, OutputSectionId};
use bald_layout_placement::Placement;
use bald_layout_script_types::{MemoryRegionUsage, ScriptItem, ScriptSecPlan};
use bald_script_sections::{Command, Sections};

/// ld.lld's `spillSections`: each output whose VMA or LMA region overflowed,
/// last first, moves its class members to their next reference, last
/// first, until its size no longer overflows either region. The next walk
/// measures the result; a member still overflowing moves on after it.
pub fn spill(
    script: &Sections,
    regions: &[MemoryRegionUsage],
    sections: &mut [OutputSection],
    plans: &mut [ScriptSecPlan],
    placements: &mut [&mut [Placement]],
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
            let item = plans[source].items.remove(index);
            if let ScriptItem::Input { section, .. } = &item {
                placements[section.file().index()][section.section().index()].out_sec = plans[target].out_sec.into();
            } else {
                sections[plans[target].out_sec].inputs.add_merged();
            }
            let at = plans[target]
                .items
                .iter()
                .position(|item| matches!(item, ScriptItem::ClassSlot { rank: slot, end: false } if *slot == rank))
                .expect("class spill target selector")
                + 1;
            plans[target].items.insert(at, item);
            // Replay computes exact alignment and size on the next address walk.
            plans[target].order_groups.clear();
        }
        if !moved.is_empty() {
            plans[source].order_groups.clear();
            spilled = true;
        }
    }
    spilled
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
) -> Option<Vec<LinkOrderTarget>> {
    let inputs = bald_layout_bin_ordering::link_order_inputs(files);
    if inputs.is_empty() {
        return None;
    }
    let mut rank = vec![usize::MAX; sections.len()];
    order.iter().enumerate().for_each(|(at, section)| rank[section.index()] = at);
    let mut keyed: Vec<_> = (0..sections.len()).map(|i| (sections[i].addr, rank[i], i)).collect();
    keyed.sort_unstable();
    let mut positions = vec![0; keyed.len()];
    keyed.iter().enumerate().for_each(|(position, &(_, _, i))| positions[i] = position as u64);
    Some(bald_layout_bin_ordering::apply_link_order(
        par,
        files,
        deletions,
        (&inputs, plans),
        sections,
        placements,
        (false, true, false),
        Some(&positions),
    ))
}
