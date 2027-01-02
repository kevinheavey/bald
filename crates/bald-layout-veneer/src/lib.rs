#![cfg_attr(doctest, doc = include_str!("../tests/section.md"))]
use bald_elf_types::SHF_ALLOC;
use bald_input_types::{FileRef, SectionFold};
use bald_layout_merge_types::OutputSectionId;
use bald_par::ParIteratorExt;
use bald_reloc_scan_ppc64_calls::{thunk_slots, thunk_slots_bound};
use bald_veneer_bins::{BranchReach, Call, Origin, WideBranchReach, call_chunks};
use bald_veneer_boundaries::{BoundarySearch, group_boundary, next_boundary};
use bald_veneer_calls::{CallTargets, VeneerLayout, aarch64_target, file_calls};
use bald_veneer_islands::{Batch, IslandRef, IslandSection, Islands, Route, RoutedGroup, VENEER_SIZE, preceding_shift};
use bald_veneer_moves::Moves;
use bald_veneer_pads::Pads;
use bald_veneer_routes::{first_use_targets, merge_keys};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicU32, Ordering};
pub fn branch_reach(limit: i64, legacy_thumb: bool) -> BranchReach {
    BranchReach::for_target(limit, legacy_thumb)
}
const REAL_THUNK_MARGIN: u64 = 1024 * 1024;
/// ARM and PowerPC have several branch ranges. AArch64 B and BL
/// reach 128 MiB. Keeping the last eighth of that range would carry
/// millions of direct branches through large links. Allow for four
/// full-size thunk groups and check the actual movement at routing.
fn near_limit(range: u64, plain_aarch64: bool) -> u64 {
    let slack = range / 8;
    range - if plain_aarch64 { slack.min(4 * REAL_THUNK_MARGIN) } else { slack }
}
/// Branches exactly at the limit were retained. Only the distances
/// strictly below it must still be in reach after the second layout.
fn still_near(limit: u64, range: u64, moved: u64) -> bool {
    range.checked_sub(limit).is_some_and(|slack| moved <= slack)
}
/// How much of the range a [`Planning::Roomy`] plan leaves free: a quarter.
const ROOM_SHIFT: u32 = 2;
/// How cautiously to plan. Each attempt follows the previous one's failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Planning {
    /// Leave out branches well within reach.
    SkipNear,
    /// Plan every branch.
    Full,
    /// Give a veneer to every branch near the range's end, and place islands
    /// well within reach. A linker script's body can lengthen branches by
    /// more than the inserted bytes: they can take a `. = ALIGN(0x200000)`
    /// past one more boundary.
    Roomy,
}
impl Planning {
    /// The next attempt after this one could not be routed.
    pub fn after_route(self) -> Option<Self> {
        match self {
            Self::SkipNear => Some(Self::Full),
            Self::Full => Some(Self::Roomy),
            Self::Roomy => None,
        }
    }
}
fn route_group(plan: &Plan, planned: u32, call: &Call) -> anyhow::Result<usize> {
    let group = (planned as usize).checked_sub(1).filter(|&group| group < plan.groups.len()).ok_or_else(|| {
        bald_error::internal(format!("aarch64 branch at {:#x} is routed through no thunk group", call.site))
    })?;
    let island = plan.groups[group];
    let section = plan
        .islands
        .sections
        .get(island.section)
        .ok_or_else(|| bald_error::internal("aarch64 thunk plan lost an output section"))?;
    if section.output != call.out_sec {
        return Err(bald_error::internal("aarch64 thunk plan routed a branch through another output section"));
    }
    Ok(group)
}
pub struct Plan {
    islands: Islands,
    wide_range: WideBranchReach,
    bases: Vec<usize>,
    /// The far branches in relocation order, by file, when each one's origin
    /// is known: routing then need not walk every relocation again.
    far: Option<Vec<Vec<Call>>>,
    /// The planning layout's output section addresses and sizes.
    addresses: Vec<(u64, u64)>,
    /// Maximum distance (exclusive) of the ordinary branches we skipped.
    near_limit: u64,
    groups: Vec<IslandRef>,
    /// One plus the index in `groups` of each call's group, or zero.
    routes: Vec<u32>,
}
impl Plan {
    pub fn islands(&self) -> &Islands {
        &self.islands
    }
}
pub fn plan(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    reach: BranchReach,
    planning: Planning,
    (stub_ends, folds): (&[StubEnd], &[SectionFold]),
) -> anyhow::Result<Option<Plan>> {
    plan_spaced(par, files, layout, reach, IslandSpacing(reach.ordinary()), planning, (stub_ends, folds))
}
/// An erratum stub group's output section, start and end, and whether it
/// precedes the input at its end.
type StubEnd = (OutputSectionId, u64, u64, bool);
#[repr(transparent)]
struct IslandSpacing(i64);

/// The inputs of the script's output sections that have calls. Such a script
/// can describe thousands, too many for a pass over all inputs for each.
struct ScriptInputs {
    /// The output section, file and section of each input, in order.
    outputs: Vec<u32>,
    inputs: Vec<(u32, u32)>,
}
impl ScriptInputs {
    fn new(par: &bald_par::Par, layout: VeneerLayout<'_, '_>, outputs: &[OutputSectionId]) -> Self {
        let mut wanted = vec![false; layout.outsecs.len()];
        for &output in outputs {
            wanted[output.index()] = layout.outsecs[output].script_index().is_some();
        }
        if !wanted.contains(&true) {
            return Self { outputs: Vec::new(), inputs: Vec::new() };
        }
        let wanted = &wanted;
        let mut rows: Vec<(u32, (u32, u32))> = (par.iter(layout.placements).enumerate())
            .flat_map_iter(|(file, placements)| {
                placements.iter().enumerate().filter_map(move |(index, placement)| {
                    let output = placement.out_sec.output_section()?;
                    wanted[output.index()].then_some((output.get(), (file as u32, index as u32)))
                })
            })
            .collect();
        par.sort_unstable(&mut rows);
        let (outputs, inputs) = rows.into_iter().unzip();
        Self { outputs, inputs }
    }

    fn of(&self, output: OutputSectionId) -> &[(u32, u32)] {
        let start = self.outputs.partition_point(|&other| other < output.get());
        let end = start + self.outputs[start..].partition_point(|&other| other == output.get());
        &self.inputs[start..end]
    }
}

fn plan_spaced(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    reach: BranchReach,
    spacing: IslandSpacing,
    planning: Planning,
    (stub_ends, folds): (&[StubEnd], &[SectionFold]),
) -> anyhow::Result<Option<Plan>> {
    let range = reach.ordinary();
    if range <= 0 {
        return Err(bald_error::internal("aarch64 branch range must be positive"));
    }
    let skip_near = planning == Planning::SkipNear;
    let aarch64 = layout.arm.is_none() && layout.ppc32.is_none() && layout.ppc64.is_none();
    // Keep the larger allowance for scripts, which can move individual
    // inputs independently of the surrounding output sections.
    let near_limit = if skip_near {
        let plain_aarch64 = aarch64 && layout.outsecs.iter().all(|section| section.script_index().is_none());
        near_limit(range as u64, plain_aarch64)
    } else {
        0
    };
    let targets = CallTargets::new(layout);
    let walked = par
        .into_iter(0..files.len())
        .map(|file_idx| bald_veneer_calls::plan_calls(files, &targets, file_idx, reach, near_limit))
        .collect::<anyhow::Result<Vec<_>>>()?;
    if !walked.iter().any(|walk| walk.out_of_range) {
        return Ok(None);
    }
    let short_range = layout.conditional_range();
    if spacing.0 > short_range && walked.iter().any(|walk| walk.short) {
        return plan_spaced(par, files, layout, reach, IslandSpacing(short_range), planning, (stub_ends, folds));
    }
    let mut bases = Vec::with_capacity(files.len() + 1);
    let mut total = 0usize;
    let exact = walked.iter().all(|walk| walk.exact);
    let mut outputs: Vec<OutputSectionId> = Vec::new();
    let mut known: FxHashSet<OutputSectionId> = FxHashSet::default();
    for walk in &walked {
        bases.push(total);
        total += walk.count;
        for &output in &walk.outputs {
            if known.insert(output) {
                outputs.push(output);
            }
        }
    }
    bases.push(total);
    if u32::try_from(total).is_err() {
        return Err(bald_error::unsupported("more than 4 billion aarch64 branch relocations"));
    }
    // Calls keep file-relative indices; binning adds each file's base.
    let by_file: Vec<Vec<Call>> = par
        .into_iter(walked)
        .map(|mut walk| {
            // A full plan keeps the near ones too: an island padded to a
            // large section alignment can push them out of range.
            if layout.arm.is_some() && skip_near {
                walk.far.retain(|call| !call.in_reach(reach.with_margin()));
            }
            walk.far
        })
        .collect();
    let stride = match (layout.ppc32.as_ref(), layout.arm) {
        (Some(_), _) => bald_elf_ppc32::THUNK_SIZE,
        (None, Some(arm)) => arm.style.slot(),
        (None, None) if layout.wide_aarch64(par, &by_file) => 32,
        (None, None) => VENEER_SIZE,
    };
    // Folded inputs share their representative's placement, but a script's
    // body lays out the representative alone.
    let scripted = || outputs.iter().any(|&output| layout.outsecs[output].script_index().is_some());
    let folded: FxHashSet<(usize, usize)> = if !folds.is_empty() && (layout.bti || scripted()) {
        folds.iter().map(|fold| (fold.removed().file().index(), fold.removed().section().index())).collect()
    } else {
        FxHashSet::default()
    };
    let is_folded = |file, section| folded.contains(&(file, section));
    // A far target without a landing pad gets one up front.
    let pads = if layout.bti && aarch64 {
        let targets = by_file.iter().flatten().map(|call| call.target).collect();
        Pads::plan(par, files, layout, targets, stub_ends, is_folded)?
    } else {
        Pads::default()
    };
    let allocated = bald_veneer_ranges::AllocatedRanges::new(layout.outsecs);
    outputs.sort_unstable_by_key(|output| output.get());
    let arch = layout.arch_name();
    let ordinary = range as u64;
    let range = spacing.0 as u64;
    let margin = REAL_THUNK_MARGIN.min(range / 2);
    let leading_reach = range - margin;
    let room = if planning == Planning::Roomy { range >> ROOM_SHIFT } else { 0 };
    let (direct, roomy_reach) = (range - room, leading_reach.saturating_sub(room));
    // Zeroed in parallel to spread page faults.
    let planned_routes: Vec<AtomicU32> = par.into_iter(0..total).map(|_| AtomicU32::new(0)).collect();
    let mut groups = Vec::new();
    let mut unwind = Vec::new();
    let mut sections = Vec::new();
    let bins = bald_veneer_bins::Bins::new(par, &by_file, &bases, &outputs, layout.outsecs, reach);
    let (inputs_ends, indices) = bald_veneer_boundaries::inputs_ends(par, layout, files, &outputs);
    let inputs = ScriptInputs::new(par, layout, &outputs);
    for ((output, inputs_end), index) in outputs.into_iter().zip(inputs_ends).zip(indices) {
        let osec = &layout.outsecs[output];
        let inputs = inputs.of(output);
        let granule = if aarch64 { 8 } else { 4 };
        let mut section = IslandSection {
            alignment: osec.align.max(if aarch64 { granule } else { 1 }),
            granule,
            phase: (osec.addr & 3) | (u64::from(layout.arm.is_some() && osec.align < 4) * 2),
            output,
            positions: Vec::new(),
            counts: Vec::new(),
            anchors: Vec::new(),
            wide: Vec::new(),
        };
        let section_index = sections.len();
        let stubs = stub_ends.iter().filter(|&&(o, _, _, lead)| o == output && !lead);
        let end = (stubs.clone().map(|&(_, _, end, _)| end)).fold(inputs_end, u64::max);
        // An island at an input's end goes past the stubs a group opens there.
        let past_stubs =
            |end: u64| stubs.clone().find(|&&(_, start, ..)| start == end).map_or(end, |&(_, _, to, _)| to);
        let past_stubs = &past_stubs;
        let is_code = |file: usize, index: usize| {
            files[file].sections[index].sh_flags & bald_elf_types::SHF_EXECINSTR != 0
                && files[file].section_geometry(index).0 > 0
                && !is_folded(file, index)
        };
        let is_code = &is_code;
        let mut boundaries = BoundarySearch::new(layout, output, end, range).with_index(index);
        if layout.outsecs[output].script_index().is_some() {
            let size = |file: usize, index: usize| files[file].section_geometry(index).0;
            let ends = layout.offsets(inputs).filter_map(|(offset, file, index)| offset.checked_add(size(file, index)));
            boundaries = boundaries.with_ends(ends.map(past_stubs));
            let code = layout.offsets(inputs).filter(|&(_, file, index)| is_code(file, index));
            boundaries = boundaries.with_code(
                code.flat_map(|(offset, file, index)| [offset, past_stubs(offset.saturating_add(size(file, index)))]),
            );
        }
        // An island never splits erratum stubs from the input they precede.
        let leads: Vec<u64> = stub_ends.iter().filter(|s| s.0 == output && s.3).map(|s| s.2).collect();
        let unled = |mut limit: u64, below: &dyn Fn(u64) -> Option<u64>| loop {
            match below(limit) {
                Some(at) if leads.contains(&at) => limit = at,
                at => break at,
            }
        };
        let below = |limit: u64| unled(limit, &|limit| boundaries.below(par, limit));
        // Only a script's output has these: elsewhere any boundary will do.
        let code_below = |limit: u64| unled(limit, &|limit| boundaries.code_below(limit));
        // Calls below this offset belong to groups already placed.
        let mut lower = 0u64;
        // The first call past a skipped branch that needs a thunk. Searching
        // again from each skipped branch would be quadratic.
        let mut next_indirect = 0u64;
        loop {
            // The earliest remaining call, ties broken by relocation order.
            let first = bins.from(output, lower).find_map(|bin| {
                bin.iter()
                    .filter(|call| call.site.wrapping_sub(osec.addr) >= lower)
                    .min_by_key(|call| (call.site, call.index))
            });
            let Some(first) = first else {
                break;
            };
            let first_offset = first
                .site
                .checked_sub(osec.addr)
                .ok_or_else(|| bald_error::internal("aarch64 branch site precedes its output section"))?;
            // Prefer a forward boundary within reach.
            let code = |reach| group_boundary(first_offset, reach, code_below).map(|position| (position, reach));
            let any = |reach| group_boundary(first_offset, reach, below).map(|position| (position, reach));
            let tight_reach = range.saturating_sub(stride);
            let reached = (code(roomy_reach).or_else(|| code(leading_reach)))
                .or_else(|| any(roomy_reach))
                .or_else(|| any(leading_reach))
                // Beside an input larger than the range the only boundary may
                // lie inside the margin: there the group's own bytes set the
                // bound.
                .or_else(|| code(tight_reach))
                .or_else(|| any(tight_reach));
            // Deep in a large input no group is near, nor needed for a branch
            // that reaches its target itself: routing checks that it still
            // does. Skip those up to the next that needs one, or that the next
            // boundary is in reach of.
            if reached.is_none() && first.direct && planning != Planning::Roomy {
                if next_indirect <= first_offset {
                    let far = bins.from(output, lower).find_map(|bin| {
                        let far = bin.iter().filter(|call| !call.direct);
                        far.map(|call| call.site.wrapping_sub(osec.addr)).filter(|&offset| offset > first_offset).min()
                    });
                    next_indirect = far.unwrap_or(u64::MAX);
                }
                let near = next_boundary(first_offset, osec.size + 1, below)
                    .map_or(u64::MAX, |position| position.saturating_sub(tight_reach).max(first_offset) + 1);
                lower = next_indirect.min(near);
                continue;
            }
            // Conditional branches set the spacing, not how far others reach:
            // deep in a large input those use the next boundary after it, or
            // the one before. No conditional branch that far past the latter
            // reaches either.
            let far = (reached.is_none() && !first.short).then(|| {
                let reach = ordinary - REAL_THUNK_MARGIN.min(ordinary / 2);
                let next = next_boundary(first_offset, reach, code_below)
                    .or_else(|| next_boundary(first_offset, reach, below))
                    .map(|position| (position, leading_reach));
                next.or_else(|| code(reach)).or_else(|| any(reach))
            });
            let far = far.flatten();
            let wide = far.is_some();
            let (range, margin) = if wide { (ordinary, REAL_THUNK_MARGIN.min(ordinary / 2)) } else { (range, margin) };
            let (mut group_position, leading_reach) = reached.or(far).ok_or_else(|| {
                anyhow::anyhow!(
                    "{arch} branch at {:#x} to {:#x} is out of range and no thunk \
                         boundary is reachable — an input section exceeds the {range}-byte \
                         branch range",
                    first.site,
                    first.target & !(1u64 << 63),
                )
            })?;
            let mut batch_end = if layout.arm.is_some() || group_position <= first_offset {
                group_position.saturating_add(leading_reach)
            } else {
                group_position
            };
            let mut crossing = 0u64;
            let (needed_calls, count, keys) = loop {
                let (section, owners, pads, ppc64) = (&section, &allocated, &pads, layout.ppc64.is_some());
                let (position, end) = (group_position, batch_end);
                let batch = Batch { section, osec, owners, pads, ppc64, stride, range: direct, lower, end, position };
                let calls = bins.between(output, lower, batch_end);
                let ((needed_calls, keys), count, own) = batch.reserve(&mut crossing, |crossing| {
                    let chunk = calls.len().div_ceil(rayon::current_num_threads()).max(1 << 14);
                    let parts: Vec<(Vec<u32>, FxHashSet<u64>, u64)> = par
                        .chunks(calls, chunk)
                        .map(|part| {
                            let (mut needed, mut keys) = (Vec::new(), FxHashSet::default());
                            let slack = batch.scan(part, crossing, |call| {
                                needed.push(call.index);
                                keys.insert(call.target);
                            });
                            (needed, keys, slack)
                        })
                        .collect();
                    let slack = parts.iter().map(|part| part.2).min().unwrap_or(u64::MAX);
                    let (needed_calls, keys): (Vec<Vec<u32>>, Vec<FxHashSet<u64>>) =
                        parts.into_iter().map(|(needed, keys, _)| (needed, keys)).unzip();
                    let keys = merge_keys(par, keys);
                    let count = match layout.ppc64 {
                        Some(_) => {
                            let group = osec.addr + group_position + preceding_shift(section, group_position, stride);
                            let slots = |&key| thunk_slots_bound(group, key, layout.ppc64_thunks);
                            keys.iter().map(slots).sum::<u64>() as usize
                        }
                        None => keys.len(),
                    };
                    ((needed_calls, keys), count, slack)
                });
                // Pads between the batch's first call and its group lengthen
                // that branch as much as the group's own entries.
                let backward = group_position <= first_offset;
                let pads_between = if backward {
                    pads.shift::<true>(output, batch_end.saturating_sub(1))
                        .saturating_sub(pads.shift::<false>(output, group_position))
                } else {
                    pads.shift::<false>(output, group_position).saturating_sub(pads.shift::<true>(output, first_offset))
                };
                let bytes = own + pads_between;
                if bytes <= margin && leading_reach < tight_reach {
                    break (needed_calls, count, keys);
                }
                if backward {
                    // A group before an oversized input moves all its calls
                    // forward. Bound the furthest call, including the group's
                    // own bytes and intervening landing pads, before batching.
                    let reachable_end = group_position.saturating_add(range.saturating_sub(bytes));
                    if batch_end <= reachable_end {
                        break (needed_calls, count, keys);
                    }
                    if reachable_end > first_offset {
                        batch_end = reachable_end;
                        continue;
                    }
                    return Err(anyhow::anyhow!(
                        "{arch} thunk group at {:#x} needs {bytes} bytes and cannot reach its first call",
                        osec.addr + group_position,
                    ));
                }
                // A dense batch can need more stubs than its reserved gap.
                let midpoint = first_offset + group_position.saturating_sub(first_offset) / 2;
                let ahead = |&position: &u64| position > first_offset;
                let earlier = code_below(midpoint + 1).filter(ahead).or_else(|| below(midpoint + 1).filter(ahead));
                let Some(position) = earlier else {
                    if group_position.saturating_sub(first_offset).saturating_add(bytes) < range {
                        break (needed_calls, count, keys);
                    }
                    return Err(anyhow::anyhow!(
                        "{arch} thunk group at {:#x} needs {bytes} bytes, exceeding its \
                         {margin}-byte reserved margin with no earlier input boundary",
                        osec.addr + group_position,
                    ));
                };
                group_position = position;
                batch_end = position;
            };
            if needed_calls.iter().any(|needed| !needed.is_empty()) {
                if layout.ppc64.is_some() {
                    unwind.extend(
                        keys.into_iter()
                            .filter(|&key| {
                                bald_reloc_scan_ppc64_calls::save_restore_len(key, layout.ppc64_thunks).is_none()
                            })
                            .map(|target| (output, target)),
                    );
                }
                let island = IslandRef { section: section_index, group: section.positions.len() };
                let laid_out =
                    |file: usize, index| files[file].section_geometry(index).0 > 0 && !is_folded(file, index);
                let beside_code = code_below(group_position.saturating_add(1)) == Some(group_position);
                let anchor = |_| match beside_code {
                    true => layout.code_anchor(inputs, group_position, is_code),
                    false => layout.insertion_anchor(output, inputs, group_position, laid_out),
                };
                section.anchors.push(osec.script_index().and_then(anchor));
                section.positions.push(group_position);
                section.counts.push(count);
                section.wide.push(wide);
                groups.push(island);
                let id = groups.len() as u32;
                par.iter(&needed_calls).flatten().for_each(|&index| {
                    planned_routes[index as usize].store(id, Ordering::Relaxed);
                });
            }
            lower = batch_end;
        }
        if !section.positions.is_empty() {
            sections.push(section);
        }
    }
    Ok(Some(Plan {
        wide_range: reach.wide(),
        islands: Islands { range: range as i64, sections, stride, ppc64: layout.ppc64.is_some(), pads, unwind },
        bases,
        far: exact.then_some(by_file),
        addresses: layout.outsecs.iter().map(|section| (section.addr, section.size)).collect(),
        near_limit,
        groups,
        routes: planned_routes.into_iter().map(AtomicU32::into_inner).collect(),
    }))
}

/// Each chunk's out-of-range branches by planned group, walking every
/// branch relocation of `layout`; `None` if one skipped as near left the
/// range.
fn walk_parts(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    range: i64,
    plan: &Plan,
) -> anyhow::Result<Option<Vec<Buckets>>> {
    let targets = CallTargets::new(layout);
    let bases = &plan.bases;
    let total = bases.last().copied().unwrap_or(0);
    let size = total.div_ceil(rayon::current_num_threads()).max(1 << 14);
    par.into_iter(call_chunks(bases, size))
        .map(|chunk| -> anyhow::Result<Option<Buckets>> {
            let mut buckets = vec![Vec::new(); plan.groups.len()];
            let mut failure: Option<anyhow::Result<()>> = None;
            for file_idx in chunk {
                let mut next = bases[file_idx];
                let end = bases[file_idx + 1];
                file_calls(files, &targets, file_idx, |call| {
                    let index = next;
                    next += 1;
                    if failure.is_some() || call.in_reach(plan.wide_range.with_ordinary(range)) {
                        return;
                    }
                    let Some(&planned) = plan.routes[..end].get(index) else {
                        return;
                    };
                    if planned == 0 {
                        failure = Some(Ok(()));
                        return;
                    }
                    match route_group(plan, planned, &call) {
                        Ok(group) => buckets[group].push((call.site, call.target)),
                        Err(error) => failure = Some(Err(error)),
                    }
                })?;
                match failure {
                    Some(Ok(())) => return Ok(None),
                    Some(Err(error)) => return Err(error),
                    None => {}
                }
                if next != end {
                    return Err(bald_error::internal("aarch64 branch relocation order changed during thunk layout"));
                }
            }
            Ok(Some(buckets))
        })
        .collect()
}
/// Each file's first index among the far branches planning kept, then their
/// total, when routing may take those alone: every branch's origin is
/// known, and no address moved far enough to take a branch skipped as near
/// out of range. Addresses only move up, by at most an output section's
/// move plus its islands (up to its alignment, for symbols assigned between
/// sections), so that bound also bounds any change in a branch's distance.
fn far_bases(plan: &Plan, layout: VeneerLayout<'_, '_>, islands: &Islands, range: i64) -> Option<Vec<usize>> {
    let far = plan.far.as_ref()?;
    if plan.near_limit != 0 {
        if plan.addresses.len() != layout.outsecs.len() {
            return None;
        }
        let mut grown = vec![0u64; layout.outsecs.len()];
        for section in &islands.sections {
            let bytes: u64 = section.spans(islands.stride).map(|(_, bytes)| bytes).sum();
            grown[section.output.index()] += bytes;
        }
        for pads in islands.pads.sections() {
            grown[pads.output.index()] += pads.total();
        }
        let mut moved = 0u64;
        for ((now, &(addr, size)), grown) in layout.outsecs.iter().zip(&plan.addresses).zip(grown) {
            if now.flags & SHF_ALLOC == 0 {
                continue;
            }
            if now.addr < addr || now.size < size {
                return None;
            }
            let end = (now.addr + now.size) - (addr + size);
            moved = moved.max((now.addr - addr + grown).max(end) + now.align.max(1));
        }
        // The extra distance must fit even for the longest omitted
        // branch. Otherwise walk every relocation again. An unplanned
        // out-of-range branch then triggers a full plan.
        if !still_near(plan.near_limit, range as u64, moved) {
            return None;
        }
    }
    let mut bases = Vec::with_capacity(far.len() + 1);
    let mut total = 0;
    for calls in far {
        bases.push(total);
        total += calls.len();
    }
    bases.push(total);
    Some(bases)
}
/// [`walk_parts`] for the far branches alone, each found again in `layout`
/// from its origin.
fn far_parts(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    range: i64,
    (plan, islands): (&Plan, &Islands),
    bases: &[usize],
) -> anyhow::Result<Option<Vec<Buckets>>> {
    let far = plan.far.as_deref().unwrap_or_default();
    // Inputs after a script anchor move as the script says, not by islands.
    let anchored =
        islands.pads.anchored() || islands.sections.iter().any(|section| section.anchors.iter().any(Option::is_some));
    let spans = islands.sections.iter().map(|section| (section.output, section.spans(islands.stride).collect()));
    let moves = (!anchored).then(|| Moves::new(&plan.addresses, layout.outsecs, spans, &islands.pads)).flatten();
    if far.len() != files.len() {
        return Err(bald_error::internal("aarch64 thunk plan lost its branch relocation counts"));
    }
    let total = bases.last().copied().unwrap_or(0);
    let size = total.div_ceil(rayon::current_num_threads()).max(1 << 14);
    par.into_iter(call_chunks(bases, size))
        .map(|chunk| -> anyhow::Result<Option<Buckets>> {
            let mut buckets = vec![Vec::new(); plan.groups.len()];
            for file_idx in chunk {
                let obj = &files[file_idx];
                for planned_call in &far[file_idx] {
                    let Origin::Known { shndx, at, sym, addend } = planned_call.origin else {
                        return Err(bald_error::internal("aarch64 thunk plan kept a branch of unknown origin"));
                    };
                    let found = || -> anyhow::Result<(u64, u64)> {
                        let placement = layout.placements[file_idx]
                            .get(shndx as usize)
                            .filter(|p| p.out_sec.output_section() == Some(planned_call.out_sec));
                        let target = aarch64_target(layout, obj, file_idx, shndx as usize, sym.index(), addend.into());
                        let (Some(placement), Some(target)) = (placement, target) else {
                            return Err(bald_error::internal(
                                "aarch64 branch changed its section or symbol during thunk layout",
                            ));
                        };
                        let osec = &layout.outsecs[planned_call.out_sec];
                        Ok((osec.addr + placement.offset + u64::from(at), target))
                    };
                    // Moved from the plan where the output's layout is known
                    // exactly; found again from its relocation otherwise.
                    let moved = moves
                        .as_ref()
                        .and_then(|moves| moves.pair(planned_call.out_sec, planned_call.site, planned_call.target));
                    let (site, target) = match moved {
                        Some(pair) => {
                            debug_assert_eq!(found().ok(), Some(pair));
                            pair
                        }
                        None => found()?,
                    };
                    let call = Call { site, target, ..*planned_call };
                    if call.in_reach(plan.wide_range.with_ordinary(range)) {
                        continue;
                    }
                    // Planned calls keep file-relative indices.
                    let planned = plan.routes[call.index as usize + plan.bases[file_idx]];
                    if planned == 0 {
                        return Ok(None);
                    }
                    let group = route_group(plan, planned, &call)?;
                    buckets[group].push((call.site, call.target));
                }
            }
            Ok(Some(buckets))
        })
        .collect()
}
/// Each planned group's out-of-range (site, target) branches from one chunk.
type Buckets = Vec<Vec<(u64, u64)>>;
/// Scan a concrete layout and retain only branches that are actually out of
/// range. Each one uses the forward group chosen during pessimistic planning.
/// `None` means a branch the plan left without a group went out of range.
pub fn route(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    range: i64,
    plan: &Plan,
    islands: &Islands,
) -> anyhow::Result<Option<Route>> {
    let bases = &plan.bases;
    let total = bases.last().copied().unwrap_or(0);
    if bases.len() != files.len() + 1 || total != plan.routes.len() {
        return Err(bald_error::internal("aarch64 thunk plan lost its branch relocation counts"));
    }
    let parts = match far_bases(plan, layout, islands, range) {
        Some(far_bases) => far_parts(par, files, layout, range, (plan, islands), &far_bases)?,
        None => walk_parts(par, files, layout, range, plan)?,
    };
    let Some(mut parts) = parts else {
        return Ok(None);
    };
    let mut by_group: Vec<Vec<Vec<(u64, u64)>>> = vec![Vec::new(); plan.groups.len()];
    for part in &mut parts {
        for (group, branches) in by_group.iter_mut().zip(part.drain(..)) {
            if !branches.is_empty() {
                group.push(branches);
            }
        }
    }
    let groups: Vec<RoutedGroup> = par
        .into_iter(by_group)
        .zip(&plan.groups)
        .map_par(|par, (parts, &island)| RoutedGroup { island, targets: first_use_targets(par, &parts), parts })
        .collect();
    let mut counts: Vec<Vec<usize>> =
        plan.islands.sections.iter().map(|section| vec![0; section.positions.len()]).collect();
    for group in &groups {
        counts[group.island.section][group.island.group] = if islands.ppc64 {
            let base = islands.group_addr(layout.outsecs, layout.placements, group.island)?;
            let reserved = islands.sections[group.island.section].counts[group.island.group];
            let exact = |at, &key| at + thunk_slots(base + at * islands.stride, key, layout.ppc64_thunks);
            if group.targets.iter().fold(0, exact) <= reserved as u64 {
                // Cleanup changes cache-line phase too: retain bounds for live keys. The plan's were
                // enough, though a target that the islands moved can have a larger one now.
                let bound = |&key| thunk_slots_bound(base, key, layout.ppc64_thunks) as usize;
                group.targets.iter().map(bound).sum::<usize>().min(reserved)
            } else {
                group.targets.iter().fold(0, exact) as usize
            }
        } else {
            group.targets.len()
        };
    }
    let mut used: FxHashSet<(OutputSectionId, u64)> = FxHashSet::default();
    if islands.pads.count() > 0 {
        let targets: FxHashSet<u64> = groups.iter().flat_map(|group| &group.targets).copied().collect();
        let pads = islands.pad_addresses(layout.outsecs, layout.placements).into_iter();
        used.extend(pads.filter(|(_, _, address, _)| targets.contains(address)).map(|(output, at, ..)| (output, at)));
    }
    let pads = islands.pads.retain(|output, target| used.contains(&(output, target)));
    Ok(Some(Route { ppc64: layout.ppc64_thunks, counts, groups, pads }))
}

#[cfg(test)]
mod tests {
    use super::{near_limit, still_near};

    #[test]
    fn omitted_branches_must_fit_the_final_range() {
        let range = 128 << 20;
        let limit = near_limit(range, true);
        assert_eq!(limit, 124 << 20);
        assert!(still_near(limit, range, 4 << 20));
        assert!(!still_near(limit, range, (4 << 20) + 1));
        assert!(!still_near(limit, range - 4, 4 << 20));
        assert!(!still_near(limit, limit - 4, 0));
    }

    #[test]
    fn small_ranges_and_other_layouts_keep_the_fractional_margin() {
        assert_eq!(near_limit(128 << 20, false), 112 << 20);
        for plain_aarch64 in [true, false] {
            assert_eq!(near_limit(128, plain_aarch64), 112);
            assert_eq!(near_limit(32 << 20, plain_aarch64), 28 << 20);
        }
    }
}
