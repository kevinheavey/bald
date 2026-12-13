#![cfg_attr(doctest, doc = include_str!("../tests/section.md"))]
use bald_elf_types::SHF_ALLOC;
use bald_input_types::FileRef;
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_records::Veneer;
use bald_par::ParIteratorExt;
use bald_reloc_scan_ppc64_calls::{thunk_slots, thunk_slots_bound};
use bald_veneer_bins::{Binned, BranchReach, Call, FileWalk, Origin, WideBranchReach, call_chunks};
use bald_veneer_boundaries::{BoundarySearch, group_boundary};
use bald_veneer_calls::{VeneerLayout, aarch64_target, file_calls, group_bytes, in_range, shares_addresses};
use bald_veneer_moves::Moves;
use bald_veneer_pads::{PAD_SIZE, PAD_TAG, Pads};
use bald_veneer_routes::{calls::CallRoutes, first_use_targets, merge_keys};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
pub fn branch_reach(limit: i64, legacy_thumb: bool) -> BranchReach {
    BranchReach::for_target(limit, legacy_thumb)
}
const VENEER_SIZE: u64 = 16;
const REAL_THUNK_MARGIN: u64 = 1024 * 1024;
const NEAR_SLACK_SHIFT: u32 = 3;
fn route_group(plan: &Plan, planned: u32, call: &Call) -> anyhow::Result<usize> {
    let group = (planned as usize).checked_sub(1).filter(|&group| group < plan.groups.len()).ok_or_else(|| {
        bald_error::internal(format!(
            "aarch64 branch at {:#x} became out of range after its batch was finalized",
            call.site,
        ))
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
#[derive(Clone)]
struct IslandSection {
    output: OutputSectionId,
    alignment: u64,
    positions: Vec<u64>,
    counts: Vec<usize>,
    phase: u64,
    /// The veneers' start alignment: 8 on AArch64, whose long-branch
    /// veneers load a 64-bit literal at a multiple of 8 into themselves,
    /// as GNU ld aligns its stubs (gold PR 28314); 4 elsewhere.
    granule: u64,
    anchors: Vec<Option<(usize, usize, u64)>>,
}
impl IslandSection {
    fn bytes(&self, position: u64, count: usize, stride: u64) -> u64 {
        // Every input's alignment divides its output's alignment. Padding
        // each insertion to that alignment preserves all following inputs
        // while keeping address, route and size calculations identical.
        let slots = if self.granule > 4 && count > 0 {
            count as u64 * stride + ((position | self.phase).wrapping_neg() & (self.granule - 1))
        } else {
            group_bytes(position | self.phase, count, stride)
        };
        slots.next_multiple_of(self.alignment)
    }
    /// Where a group's veneers start given where its island starts
    /// (`start`): aligned to the granule when the island has room for that.
    fn first_slot(&self, start: u64, group: usize, stride: u64) -> u64 {
        let (position, count) = (self.positions[group], self.counts[group]);
        let (raw, aligned) = (start.next_multiple_of(4), start.next_multiple_of(self.granule));
        if aligned + count as u64 * stride <= start + self.bytes(position, count, stride) { aligned } else { raw }
    }
    fn spans(&self, stride: u64) -> impl Iterator<Item = (u64, u64)> + '_ {
        let groups = self.positions.iter().zip(&self.counts);
        groups.map(move |(&at, &count)| (at, self.bytes(at, count, stride)))
    }
}
#[derive(Clone, Default)]
pub struct Islands {
    range: i64,
    sections: Vec<IslandSection>,
    stride: u64,
    ppc64: bool,
    pads: Pads,
    /// PPC target inventory fixes FDE capacity before addresses are assigned.
    unwind: Vec<(OutputSectionId, u64)>,
}
impl Islands {
    pub fn unwind(&self) -> &[(OutputSectionId, u64)] {
        &self.unwind
    }
    pub fn groups(&self) -> Vec<(OutputSectionId, u64)> {
        (self.sections.iter())
            .flat_map(|s| s.positions.iter().zip(&s.counts).map(move |p| (s.output, p)))
            .filter_map(|(output, (&position, &count))| (count > 0).then_some((output, position)))
            .collect()
    }
    fn slot_offsets(&self, base: u64, targets: &[u64], policy: bald_elf_ppc64::ThunkPolicy) -> (Vec<u64>, usize) {
        let mut slots = 0u64;
        let offsets = targets
            .iter()
            .map(|&target| {
                let offset = slots * self.stride;
                slots += if self.ppc64 { thunk_slots(base + offset, target, policy) } else { 1 };
                offset
            })
            .collect();
        (offsets, slots as usize)
    }
    pub fn apply(&self, par: &bald_par::Par, bin: &mut Bin) {
        let pad_outputs = self.pads.sections().iter().map(|pads| pads.output);
        let mut outputs: Vec<OutputSectionId> = self.sections.iter().map(|s| s.output).chain(pad_outputs).collect();
        outputs.sort_unstable();
        outputs.dedup();
        for output in outputs {
            let thunks = self.sections.iter().find(|section| section.output == output);
            let mut prefix = vec![0u64];
            for (_, bytes) in thunks.iter().flat_map(|s| s.spans(self.stride)) {
                prefix.push(prefix.last().copied().unwrap() + bytes);
            }
            let pads = self.pads.section(output);
            let total = prefix.last().copied().unwrap() + pads.map_or(0, |pads| pads.total());
            if total == 0 {
                continue;
            }
            // Island offsets are aligned to the granule; so must be the section.
            if let Some(section) = thunks.filter(|section| section.granule > 4 && prefix.last() != Some(&0)) {
                let align = &mut bin.outsecs.secs[output].align;
                *align = (*align).max(section.granule);
            }
            let groups = thunks.iter().flat_map(|s| s.spans(self.stride));
            let mut scripted = true;
            for (i, (position, bytes)) in groups.enumerate() {
                let anchor = thunks.and_then(|s| s.anchors[i]);
                scripted &= bytes == 0
                    || if let Some(anchor) = anchor {
                        bin.insert_at_input(output, anchor, bytes)
                    } else {
                        bin.insert_in_script(output, position, bytes)
                    };
            }
            for (position, bytes) in pads.iter().flat_map(|pads| pads.groups()) {
                scripted &= bytes == 0 || bin.insert_before_input(output, position, bytes);
            }
            par.iter_mut(&mut bin.placements).for_each(|placements| {
                for placement in placements.iter_mut() {
                    if placement.out_sec.output_section() != Some(output) {
                        continue;
                    }
                    let offset = placement.offset;
                    if let Some(section) = thunks {
                        let groups = section.positions.partition_point(|&p| p <= offset);
                        placement.offset += prefix[groups];
                    }
                    placement.offset += pads.map_or(0, |pads| pads.shift(offset, true));
                }
            });
            if scripted {
                continue;
            }
            let size = bin.outsecs.secs[output].size;
            let padding =
                thunks.and_then(|section| section.positions.last()).map_or(0, |&last| last.saturating_sub(size));
            bin.outsecs.secs[output].size += total + padding;
        }
    }
    fn thunk_shift(&self, output: OutputSectionId, offset: u64) -> u64 {
        (self.sections.iter().find(|section| section.output == output))
            .map_or(0, |section| preceding_shift(section, offset, self.stride))
    }
    fn address(&self, outsecs: &[OutputSection], output: OutputSectionId, offset: u64) -> u64 {
        let pads = self.pads.shift::<true>(output, offset);
        outsecs[output].addr + offset + self.thunk_shift(output, offset) + pads
    }
    fn pad_addresses(&self, outsecs: &[OutputSection]) -> FxHashMap<u64, u64> {
        let mut addresses = FxHashMap::default();
        for section in self.pads.sections() {
            let base = outsecs[section.output].addr;
            for (position, before, target) in section.pads() {
                let pad = base + position + self.thunk_shift(section.output, position) + before;
                addresses.insert(self.address(outsecs, section.output, target), pad);
            }
        }
        addresses
    }
    fn group_addr(
        &self,
        outsecs: &[OutputSection],
        placements: &[&mut [bald_layout_placement::Placement]],
        island: IslandRef,
    ) -> anyhow::Result<u64> {
        let section = self
            .sections
            .get(island.section)
            .ok_or_else(|| bald_error::internal("aarch64 thunk route names a missing output section"))?;
        let position = *section
            .positions
            .get(island.group)
            .ok_or_else(|| bald_error::internal("aarch64 thunk route names a missing group"))?;
        if let Some((file, index, delta)) = section.anchors[island.group] {
            let placement = placements[file][index];
            // Input placement already includes shifts surviving script replay.
            // A zero-delta island precedes that input, so undo its own bytes.
            let before = if delta == 0 {
                section.bytes(section.positions[island.group], section.counts[island.group], self.stride)
            } else {
                0
            };
            let start = outsecs[section.output].addr + placement.offset + delta - before;
            return Ok(section.first_slot(start, island.group, self.stride));
        }
        let shift: u64 = section.spans(self.stride).take(island.group).map(|(_, b)| b).sum();
        let pads = self.pads.shift::<false>(section.output, position);
        if section.granule > 4 {
            let start = outsecs[section.output].addr + position + shift + pads;
            return Ok(section.first_slot(start, island.group, self.stride));
        }
        let start = (outsecs[section.output].addr + position).next_multiple_of(4);
        Ok(start + shift + pads)
    }
    pub fn slack_is_negligible(&self, route: &Route, outsecs: &[OutputSection]) -> bool {
        let reserved: usize = self.sections.iter().flat_map(|s| s.counts.iter()).sum();
        let needed: usize = route.counts.iter().flatten().sum();
        let unused = reserved.saturating_sub(needed) as u64 * self.stride
            + (self.pads.count() - route.pads.count()) as u64 * PAD_SIZE;
        let sections: u64 = self.sections.iter().map(|section| outsecs[section.output].size).sum();
        unused.saturating_mul(256) <= sections
    }
    pub fn shrink_to(&self, route: &Route) -> anyhow::Result<Option<Self>> {
        if self.sections.len() != route.counts.len() {
            return Err(bald_error::internal("aarch64 thunk cleanup returned the wrong number of output sections"));
        }
        let mut shrunk = self.clone();
        let mut changed = route.pads != self.pads;
        shrunk.pads = route.pads.clone();
        for (section, routed) in shrunk.sections.iter_mut().zip(&route.counts) {
            if section.counts.len() != routed.len() {
                return Err(bald_error::internal("aarch64 thunk cleanup returned the wrong number of groups"));
            }
            for (reserved, &needed) in section.counts.iter_mut().zip(routed) {
                if needed > *reserved {
                    return Err(bald_error::internal(format!(
                        "aarch64 linear thunk plan reserved {reserved} entries but needs {needed}"
                    )));
                }
                changed |= needed != *reserved;
                *reserved = needed;
            }
        }
        Ok(changed.then_some(shrunk))
    }
}
#[derive(Clone, Copy)]
struct IslandRef {
    section: usize,
    group: usize,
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
    /// Branches that could not leave the range were left unplanned.
    skipped_near: bool,
    groups: Vec<IslandRef>,
    /// One plus the index in `groups` of each call's group, or zero.
    routes: Vec<u32>,
}
impl Plan {
    pub fn islands(&self) -> &Islands {
        &self.islands
    }
}
fn preceding_shift(groups: &IslandSection, offset: u64, stride: u64) -> u64 {
    let spans = groups.spans(stride).take_while(|&(position, _)| position <= offset);
    spans.map(|(_, bytes)| bytes).sum()
}
/// One candidate island and the half-open batch it serves.
struct Batch<'a> {
    section: &'a IslandSection,
    osec: &'a OutputSection,
    owners: &'a bald_veneer_ranges::AllocatedRanges,
    pads: &'a Pads,
    ppc64: bool,
    stride: u64,
    range: u64,
    lower: u64,
    end: u64,
    position: u64,
}
impl Batch<'_> {
    /// None requests a thunk. Otherwise bound how far we can still move
    /// the branch's site before losing direct reach across this island.
    fn direct_slack(&self, call: &Binned, crossing: u64) -> Option<u64> {
        let Self { section, osec, owners, pads, ppc64, stride, range, lower, end, position } = *self;
        let output = section.output;
        let site_offset = call.site.wrapping_sub(osec.addr);
        if site_offset < lower || site_offset >= end {
            return Some(u64::MAX);
        }
        // Only unique destinations before this island have final addresses.
        // Sites at or beyond it still move by the island's own bytes.
        let after = site_offset >= position;
        owners
            .local_target_offset(output, osec, call.target)
            .filter(|_| !ppc64 || call.target & 2 == 0)
            .filter(|&target_offset| target_offset < position)
            .and_then(|target_offset| {
                let shift = |at| preceding_shift(section, at, stride) + pads.shift::<true>(output, at);
                let final_site = call.site + shift(site_offset) + if after { crossing } else { 0 };
                let final_target = osec.addr + target_offset + shift(target_offset);
                let slack = if after { (final_target + range).saturating_sub(final_site) } else { u64::MAX };
                in_range(final_site, final_target, range as i64).then_some(slack)
            })
    }
    fn scan(&self, part: &[Binned], crossing: u64, mut need: impl FnMut(&Binned)) -> u64 {
        let mut slack = u64::MAX;
        for call in part {
            match self.direct_slack(call, crossing) {
                Some(left) => slack = slack.min(left),
                None => need(call),
            }
        }
        slack
    }
    /// Recompute when the new slots would carry a direct call out of range.
    fn reserve<T>(&self, crossing: &mut u64, mut scan: impl FnMut(u64) -> (T, usize, u64)) -> (T, usize, u64) {
        loop {
            let (needed, count, slack) = scan(*crossing);
            let own = self.section.bytes(self.position, count, self.stride);
            if own.saturating_sub(*crossing) <= slack {
                return (needed, count, own);
            }
            *crossing = own;
        }
    }
}
/// Build a grow-only thunk plan in a single forward scan of each executable
/// output section. A real link keeps 1 MiB for each group's entries; the
/// synthetic small-range tests reserve half their range instead.
///
/// `None` means the island-free layout has no out-of-range branch: the
/// ordinary AArch64 link, like every x86-64 link, needs no thunks.
/// `stub_ends` says where erratum stubs end in their output sections: a
/// group after the last input section goes past any there; stubs flagged
/// as preceding the input at their end take no island between them.
pub fn plan(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    reach: BranchReach,
    skip_near: bool,
    stub_ends: &[(OutputSectionId, u64, u64, bool)],
) -> anyhow::Result<Option<Plan>> {
    plan_spaced(par, files, layout, reach, IslandSpacing(reach.ordinary()), skip_near, stub_ends)
}
#[repr(transparent)]
struct IslandSpacing(i64);

fn plan_spaced(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    reach: BranchReach,
    spacing: IslandSpacing,
    skip_near: bool,
    stub_ends: &[(OutputSectionId, u64, u64, bool)],
) -> anyhow::Result<Option<Plan>> {
    let range = reach.ordinary();
    if range <= 0 {
        return Err(bald_error::internal("aarch64 branch range must be positive"));
    }
    let near_limit = if skip_near { (range as u64) - ((range as u64) >> NEAR_SLACK_SHIFT) } else { 0 };
    let walked = par
        .into_iter(0..files.len())
        .map(|file_idx| -> anyhow::Result<FileWalk> {
            let mut walk = FileWalk {
                count: 0,
                far: Vec::new(),
                out_of_range: false,
                short: false,
                exact: true,
                outputs: Vec::new(),
            };
            file_calls(files, layout, file_idx, |call| {
                walk.observe(call, reach, near_limit, skip_near);
            })?;
            Ok(walk)
        })
        .collect::<anyhow::Result<Vec<_>>>()?;
    if !walked.iter().any(|walk| walk.out_of_range) {
        return Ok(None);
    }
    let short_range = layout.conditional_range();
    if spacing.0 > short_range && walked.iter().any(|walk| walk.short) {
        let branches = if layout.ppc64.is_some() { range } else { short_range };
        return plan_spaced(
            par,
            files,
            layout,
            reach.wide().with_ordinary(branches),
            IslandSpacing(short_range),
            skip_near,
            stub_ends,
        );
    }
    let mut bases = Vec::with_capacity(files.len() + 1);
    let mut total = 0usize;
    let exact = walked.iter().all(|walk| walk.exact);
    let mut outputs: Vec<OutputSectionId> = Vec::new();
    for walk in &walked {
        bases.push(total);
        total += walk.count;
        for &output in &walk.outputs {
            if !outputs.contains(&output) {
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
    // A far target without a landing pad gets one up front.
    let aarch64 = layout.arm.is_none() && layout.ppc32.is_none() && layout.ppc64.is_none();
    let pads = if layout.bti && aarch64 {
        let targets = by_file.iter().flatten().map(|call| call.target).collect();
        let leads = stub_ends.iter().filter(|s| s.3).map(|&(output, start, end, _)| (output, end, start)).collect();
        Pads::plan(par, files, layout, targets, leads)?
    } else {
        Pads::default()
    };
    let allocated = bald_veneer_ranges::AllocatedRanges::new(layout.outsecs);
    outputs.sort_unstable_by_key(|output| output.get());
    let arch = layout.arch_name();
    let range = spacing.0 as u64;
    let margin = REAL_THUNK_MARGIN.min(range / 2);
    let leading_reach = range - margin;
    // Zeroed in parallel to spread page faults.
    let mut planned_routes: Vec<u32> = par.into_iter(0..total).map(|_| 0).collect();
    let mut groups = Vec::new();
    let mut unwind = Vec::new();
    let mut sections = Vec::new();
    let bins = bald_veneer_bins::Bins::new(par, &by_file, &bases, &outputs, layout.outsecs);
    let (inputs_ends, indices) = bald_veneer_boundaries::inputs_ends(par, layout, files, &outputs);
    for ((output, inputs_end), index) in outputs.into_iter().zip(inputs_ends).zip(indices) {
        let osec = &layout.outsecs[output];
        let granule = if aarch64 { 8 } else { 4 };
        let mut section = IslandSection {
            alignment: osec.align.max(if aarch64 { granule } else { 1 }),
            granule,
            phase: (osec.addr & 3) | (u64::from(layout.arm.is_some() && osec.align < 4) * 2),
            output,
            positions: Vec::new(),
            counts: Vec::new(),
            anchors: Vec::new(),
        };
        let section_index = sections.len();
        let stubs = stub_ends.iter().filter(|&&(o, _, _, lead)| o == output && !lead);
        let end = (stubs.clone().map(|&(_, _, end, _)| end)).fold(inputs_end, u64::max);
        // An island at an input's end goes past the stubs a group opens there.
        let past_stubs =
            |end: u64| stubs.clone().find(|&&(_, start, ..)| start == end).map_or(end, |&(_, _, to, _)| to);
        let past_stubs = &past_stubs;
        let mut boundaries = BoundarySearch::new(layout, output, end, range).with_index(index);
        if layout.outsecs[output].script_index().is_some() {
            boundaries = boundaries.with_ends(layout.placements.iter().zip(files).flat_map(|(placed, file)| {
                placed.iter().enumerate().filter_map(move |(i, p)| {
                    (p.out_sec.output_section() == Some(output))
                        .then(|| p.offset.checked_add(file.section_geometry(i).0))
                        .flatten()
                        .map(past_stubs)
                })
            }));
        }
        // An island never splits erratum stubs from the input they precede.
        let leads: Vec<u64> = stub_ends.iter().filter(|s| s.0 == output && s.3).map(|s| s.2).collect();
        let below = |mut limit: u64| loop {
            match boundaries.below(par, limit) {
                Some(at) if leads.contains(&at) => limit = at,
                at => break at,
            }
        };
        // Calls below this offset belong to groups already placed.
        let mut lower = 0u64;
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
            let mut group_position = group_boundary(first_offset, leading_reach, below).ok_or_else(|| {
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
                let batch = Batch { section, osec, owners, pads, ppc64, stride, range, lower, end, position };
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
                if bytes <= margin {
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
                let Some(position) = below(midpoint + 1).filter(|&p| p > first_offset) else {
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
                section.anchors.push(osec.script_index().and_then(|_| layout.insertion_anchor(output, group_position)));
                section.positions.push(group_position);
                section.counts.push(count);
                groups.push(island);
                let id = groups.len() as u32;
                let routes = bald_parallel_write::SharedMut::new(&mut planned_routes);
                par.iter(&needed_calls).flatten().for_each(|&index| {
                    // SAFETY: disjoint batches contain each call index once.
                    unsafe { routes.write(index as usize, id) };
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
        skipped_near: skip_near,
        groups,
        routes: planned_routes,
    }))
}

/// Exact routing result for a concrete layout.
pub struct Route {
    ppc64: bald_elf_ppc64::ThunkPolicy,
    counts: Vec<Vec<usize>>,
    groups: Vec<RoutedGroup>,
    /// The pads some veneer goes through.
    pads: Pads,
}
/// One planned thunk group's out-of-range (site, target) branches, in
/// relocation order across `parts`, and its targets in order of first use.
struct RoutedGroup {
    island: IslandRef,
    parts: Vec<Vec<(u64, u64)>>,
    targets: Vec<u64>,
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
                file_calls(files, layout, file_idx, |call| {
                    let index = next;
                    next += 1;
                    if failure.is_some() || call.in_reach(plan.wide_range.with_ordinary(range)) {
                        return;
                    }
                    let Some(&planned) = plan.routes[..end].get(index) else {
                        return;
                    };
                    if planned == 0 && plan.skipped_near {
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
    if plan.skipped_near {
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
        if moved > (range as u64) >> NEAR_SLACK_SHIFT {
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
    let anchored = islands.sections.iter().any(|section| section.anchors.iter().any(Option::is_some));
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
                    let moved = moves.as_ref().and_then(|moves| {
                        let site = moves.site(planned_call.out_sec, planned_call.site)?;
                        Some((site, moves.target(planned_call.target)?))
                    });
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
                    if planned == 0 && plan.skipped_near {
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
/// `None` means a branch the plan skipped as near went out of range.
pub fn route(
    par: &bald_par::Par,
    files: &[FileRef],
    layout: VeneerLayout<'_, '_>,
    range: i64,
    plan: &Plan,
    islands: &Islands,
) -> anyhow::Result<Option<Route>> {
    let range = if layout.ppc64.is_some() { range } else { range.min(plan.islands.range) };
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
            // Cleanup changes cache-line phase too: retain bounds for live keys.
            group.targets.iter().map(|&key| thunk_slots_bound(base, key, layout.ppc64_thunks) as usize).sum()
        } else {
            group.targets.len()
        };
    }
    let addresses = islands.pad_addresses(layout.outsecs);
    let used: FxHashSet<u64> = (groups.iter().flat_map(|group| &group.targets))
        .copied()
        .filter(|target| addresses.contains_key(target))
        .collect();
    let pads = (islands.pads).retain(|output, target| used.contains(&islands.address(layout.outsecs, output, target)));
    Ok(Some(Route { ppc64: layout.ppc64_thunks, counts, groups, pads }))
}
/// One thunk group's (site, veneer) redirects and its veneers by target.
type GroupRoutes = (Vec<(u64, u64)>, Vec<Veneer>);
/// Materialize the exact veneer tables and site-to-veneer redirects for the
/// final layout. Unused capacity is harmless padding; exact reachability and
/// the planner's capacity bound are checked before anything is emitted.
#[expect(clippy::too_many_arguments, reason = "finalize's inputs and the Par its routes are built on")]
pub fn finalize(
    par: &bald_par::Par,
    outsecs: &[OutputSection],
    placements: &[&mut [bald_layout_placement::Placement]],
    veneers: &mut Vec<Veneer>,
    veneer_route: &mut CallRoutes,
    islands: &Islands,
    route: &Route,
    range: i64,
) -> anyhow::Result<()> {
    let range = range.min(islands.range);
    if !veneer_route.is_empty() {
        return Err(bald_error::internal("aarch64 veneer redirects were finalized twice"));
    }
    let pads = islands.pad_addresses(outsecs);
    let groups = par
        .iter(&route.groups)
        .map_par(|par, group| group_routes(par, outsecs, placements, islands, group, range, &pads, route.ppc64))
        .collect::<Vec<_>>();
    let mut redirects = Vec::with_capacity(groups.len());
    let mut aliased = Vec::new();
    for (group, routed) in groups.into_iter().zip(&route.groups) {
        let (mut group_redirects, group_veneers) = group?;
        let output = islands.sections[routed.island.section].output;
        let osec = &outsecs[output];
        if shares_addresses(outsecs, osec) {
            for (site, veneer) in &mut group_redirects {
                aliased.push(((osec.offset + (*site - osec.addr)).get(), *veneer));
                *veneer = bald_veneer_routes::ALIASED;
            }
        }
        redirects.push(group_redirects);
        veneers.extend(group_veneers.into_iter().map(|v| v.in_section(output)));
    }
    let mut pad_stubs: Vec<Veneer> = Vec::with_capacity(pads.len());
    for (&target, &pad) in &pads {
        if !in_range(pad + 4, target, range) {
            return Err(bald_error::internal(format!(
                "aarch64 landing pad at {pad:#x} is out of range of its target {target:#x}"
            )));
        }
        pad_stubs.push(Veneer::new(pad, target | PAD_TAG));
    }
    pad_stubs.sort_unstable_by_key(|pad| pad.address);
    veneers.extend(pad_stubs);
    *veneer_route = CallRoutes::from_parts(par, &redirects).with_aliased(aliased);
    Ok(())
}
/// A group's targets take slots in order of their first branch; a veneer to
/// a target in `pads` branches to its pad instead.
#[expect(clippy::too_many_arguments, reason = "the group's inputs and the Par its redirects are built on")]
fn group_routes(
    par: &bald_par::Par,
    outsecs: &[OutputSection],
    placements: &[&mut [bald_layout_placement::Placement]],
    islands: &Islands,
    group: &RoutedGroup,
    range: i64,
    pads: &FxHashMap<u64, u64>,
    policy: bald_elf_ppc64::ThunkPolicy,
) -> anyhow::Result<GroupRoutes> {
    if group.targets.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let capacity = islands.sections[group.island.section].counts[group.island.group];
    let base = islands.group_addr(outsecs, placements, group.island)?;
    let (offsets, used) = islands.slot_offsets(base, &group.targets, policy);
    if used > capacity {
        return Err(bald_error::internal(format!("thunk group reserved {capacity} entries but needs more")));
    }
    let output = &outsecs[islands.sections[group.island.section].output];
    if base + used as u64 * islands.stride > output.addr + output.size {
        return Err(bald_error::internal("thunk group extends beyond its output section"));
    }
    let slots: FxHashMap<u64, u64> =
        (group.targets.iter().copied()).zip(offsets.iter().map(|offset| base + offset)).collect();
    // One part can hold a million branches: split within parts.
    let redirects: Vec<(u64, u64)> = par
        .iter(&group.parts)
        .map_par(|par, part| par.iter(part).map(|&(site, target)| (site, slots[&target])))
        .flatten()
        .collect();
    if let Some(&(site, address)) = par.iter(&redirects).find_first(|&&(site, address)| !in_range(site, address, range))
    {
        return Err(bald_error::internal(format!(
            "aarch64 veneer at {address:#x} is out of range of the branch at {site:#x}"
        )));
    }
    let mut group_veneers: Vec<Veneer> = slots
        .into_iter()
        .map(|(target, address)| Veneer::new(address, *pads.get(&target).unwrap_or(&target)))
        .collect();
    group_veneers.sort_unstable_by_key(|veneer| veneer.target);
    Ok((redirects, group_veneers))
}

#[cfg(test)]
mod tests {
    include!("../tests/proofs/batch.rs");
}
