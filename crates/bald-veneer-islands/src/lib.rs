//! Thunk islands: where each output section's veneer groups go, how many
//! slots each reserves, how inserting them shifts the layout, and the final
//! veneers and branch redirects once a concrete layout is routed.
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Placements;
use bald_layout_records::Veneer;
use bald_par::ParIteratorExt;
use bald_reloc_scan_ppc64_calls::thunk_slots;
use bald_veneer_bins::Binned;
use bald_veneer_calls::{group_bytes, in_range, sharing_addresses};
use bald_veneer_pads::{InputOffset, PAD_SIZE, PAD_TAG, Pads};
use bald_veneer_routes::calls::CallRoutes;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
pub const VENEER_SIZE: u64 = 16;
#[derive(Clone)]
pub struct IslandSection {
    pub output: OutputSectionId,
    pub alignment: u64,
    pub positions: Vec<u64>,
    pub counts: Vec<usize>,
    pub phase: u64,
    /// The veneers' start alignment: 8 on AArch64, whose long-branch
    /// veneers load a 64-bit literal at a multiple of 8 into themselves,
    /// as GNU ld aligns its stubs (gold PR 28314); 4 elsewhere.
    pub granule: u64,
    pub anchors: Vec<Option<InputOffset>>,
    /// Which groups serve branches from beyond a conditional one's reach.
    pub wide: Vec<bool>,
}
impl IslandSection {
    pub fn bytes(&self, position: u64, count: usize, stride: u64) -> u64 {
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
    pub fn spans(&self, stride: u64) -> impl Iterator<Item = (u64, u64)> + '_ {
        let groups = self.positions.iter().zip(&self.counts);
        groups.map(move |(&at, &count)| (at, self.bytes(at, count, stride)))
    }
    /// The bytes of the islands anchored at `at` that `groups` accepts. One
    /// position can take several, in group order: an input longer than a
    /// branch reaches has only its start for its own first calls too.
    fn anchored_bytes(&self, at: InputOffset, stride: u64, groups: impl Fn(usize) -> bool) -> u64 {
        let spans = self.spans(stride).zip(&self.anchors).enumerate();
        spans.filter(|&(i, (_, &anchor))| anchor == Some(at) && groups(i)).map(|(_, ((_, bytes), _))| bytes).sum()
    }
}
#[derive(Clone, Default)]
pub struct Islands {
    pub range: i64,
    /// In the order of their output sections.
    pub sections: Vec<IslandSection>,
    pub stride: u64,
    pub ppc64: bool,
    pub pads: Pads,
    /// PPC target inventory fixes FDE capacity before addresses are assigned.
    pub unwind: Vec<(OutputSectionId, u64)>,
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
        let mut thunks_of: FxHashMap<OutputSectionId, &IslandSection> = FxHashMap::default();
        for section in &self.sections {
            thunks_of.entry(section.output).or_insert(section);
        }
        // A script can have thousands of outputs with thunks.
        let mut plan_of: FxHashMap<OutputSectionId, usize> = FxHashMap::default();
        for (at, plan) in bin.script_plans.iter().enumerate() {
            plan_of.entry(plan.out_sec).or_insert(at);
        }
        // How the inputs of each output move, by its place in `moves`. Under
        // `--unique` each input can have an output of its own.
        let mut moves: Vec<(Option<&IslandSection>, Vec<u64>, Option<&bald_veneer_pads::PadSection>)> = Vec::new();
        let mut move_of = vec![u32::MAX; bin.outsecs.secs.len()];
        for output in outputs {
            let thunks = thunks_of.get(&output).copied();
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
            let insertions = thunks.map_or(0, |s| s.positions.len()) + pads.map_or(0, |pads| pads.groups().len());
            let mut room = plan_of.get(&output).map(|&plan| bin.script_room_at(plan, insertions));
            let mut scripted = room.is_some();
            for (i, (position, bytes)) in groups.enumerate() {
                let anchor = thunks.and_then(|s| s.anchors[i]);
                let Some(room) = room.as_mut().filter(|_| bytes != 0) else { continue };
                scripted &= match anchor {
                    Some(anchor) => room.at_input(anchor, bytes),
                    None => room.at(position, bytes),
                };
            }
            for (group, _, bytes) in pads.iter().flat_map(|pads| pads.groups()) {
                let Some(room) = room.as_mut().filter(|_| bytes != 0) else { continue };
                scripted &= match group.anchor {
                    Some(anchor) => room.at_input(anchor.input, bytes),
                    None => room.before_input(group.position, bytes),
                };
            }
            drop(room);
            move_of[output.index()] = moves.len() as u32;
            moves.push((thunks, prefix, pads));
            if scripted {
                continue;
            }
            let size = bin.outsecs.secs[output].size;
            let padding =
                thunks.and_then(|section| section.positions.last()).map_or(0, |&last| last.saturating_sub(size));
            bin.outsecs.secs[output].size += total + padding;
        }
        if moves.is_empty() {
            return;
        }
        par.iter_mut(&mut bin.placements).for_each(|placements| {
            for i in 0..placements.len() {
                let placement = placements.at(i);
                let Some(output) = placement.out_sec.output_section() else { continue };
                let Some((thunks, prefix, pads)) = moves.get(move_of[output.index()] as usize) else { continue };
                let offset = placement.offset;
                let mut after = offset;
                if let Some(section) = thunks {
                    let groups = section.positions.partition_point(|&p| p <= offset);
                    after += prefix[groups];
                }
                placements.set_offset(i, after + pads.map_or(0, |pads| pads.shift(offset, true)));
            }
        });
    }
    fn thunk_shift(&self, output: OutputSectionId, offset: u64) -> u64 {
        self.section(output).map_or(0, |section| preceding_shift(section, offset, self.stride))
    }
    fn section(&self, output: OutputSectionId) -> Option<&IslandSection> {
        let at = self.sections.binary_search_by_key(&output.get(), |section| section.output.get());
        at.ok().map(|at| &self.sections[at])
    }
    fn address(&self, outsecs: &[OutputSection], output: OutputSectionId, offset: u64) -> u64 {
        let pads = self.pads.shift::<true>(output, offset);
        outsecs[output].addr + offset + self.thunk_shift(output, offset) + pads
    }
    /// Every pad in a concrete layout, as its target's output section and
    /// island-free offset, the target's address, and the pad's.
    pub fn pad_addresses(
        &self,
        outsecs: &[OutputSection],
        placements: &[Placements],
    ) -> Vec<(OutputSectionId, u64, u64, u64)> {
        let mut addresses = Vec::with_capacity(self.pads.count());
        for section in self.pads.sections() {
            let output = section.output;
            let base = outsecs[output].addr;
            let placed = |(file, index, delta): InputOffset| base + placements[file].at(index).offset + delta;
            for (group, before, bytes) in section.groups() {
                let start = match group.anchor {
                    None => base + group.position + self.thunk_shift(output, group.position) + before,
                    // Input placement already includes shifts surviving script
                    // replay: the group ends where the input (or its stubs)
                    // starts, or follows an island at the last input's end.
                    Some(anchor) if anchor.input.2 == 0 => placed(anchor.input) - anchor.stubs - bytes,
                    Some(anchor) => {
                        let islands = self.section(output);
                        let bytes = islands.map_or(0, |i| i.anchored_bytes(anchor.input, self.stride, |_| true));
                        placed(anchor.input) + bytes
                    }
                };
                addresses.extend(group.targets.iter().enumerate().map(|(k, target)| {
                    let address = match group.anchor {
                        None => self.address(outsecs, output, target.offset),
                        Some(_) => placed(target.input),
                    };
                    (output, target.offset, address, start + k as u64 * PAD_SIZE)
                }));
            }
        }
        addresses
    }
    /// The bytes of `output`'s island anchored at `at`, if any.
    pub fn group_addr(
        &self,
        outsecs: &[OutputSection],
        placements: &[Placements],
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
        if let Some(anchor @ (file, index, delta)) = section.anchors[island.group] {
            // Input placement already includes shifts surviving script replay.
            // Islands at an input's start precede it and any landing pads
            // there, so undo their bytes; those at its end follow in turn.
            let placed = outsecs[section.output].addr + placements[file].at(index).offset;
            let start = if delta == 0 {
                let pads = self.pads.section(section.output).map_or(0, |pads| pads.before_input((file, index)));
                placed - pads - section.anchored_bytes(anchor, self.stride, |group| group >= island.group)
            } else {
                placed + delta + section.anchored_bytes(anchor, self.stride, |group| group < island.group)
            };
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
pub struct IslandRef {
    pub section: usize,
    pub group: usize,
}
pub fn preceding_shift(groups: &IslandSection, offset: u64, stride: u64) -> u64 {
    let spans = groups.spans(stride).take_while(|&(position, _)| position <= offset);
    spans.map(|(_, bytes)| bytes).sum()
}
/// One candidate island and the half-open batch it serves.
pub struct Batch<'a> {
    pub section: &'a IslandSection,
    pub osec: &'a OutputSection,
    pub owners: &'a bald_veneer_ranges::AllocatedRanges,
    pub pads: &'a Pads,
    pub ppc64: bool,
    pub stride: u64,
    pub range: u64,
    pub lower: u64,
    pub end: u64,
    pub position: u64,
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
    /// In a forward batch with no landing pads and all earlier islands
    /// behind it, every site moves by the same amount. The target moves by
    /// at most that much. Only a backward branch close to its limit needs
    /// a walk of earlier islands.
    fn forward_direct(&self, call: &Binned, site_shift: u64) -> bool {
        let offset = call.site.wrapping_sub(self.osec.addr);
        if offset < self.lower || offset >= self.end {
            return true;
        }
        let Some(target) = self.owners.local_target_offset(self.section.output, self.osec, call.target) else {
            return false;
        };
        if target >= self.position {
            return false;
        }
        if call.target >= call.site {
            return call.target - call.site < self.range;
        }
        let distance = call.site - call.target;
        if distance > self.range {
            return false;
        }
        if self.range - distance >= site_shift {
            return true;
        }
        let target_shift = preceding_shift(self.section, target, self.stride);
        site_shift - target_shift <= self.range - distance
    }

    pub fn scan(&self, part: &[Binned], crossing: u64, mut need: impl FnMut(&Binned)) -> u64 {
        if self.position >= self.end
            && !self.ppc64
            && self.pads.sections().is_empty()
            && self.section.positions.iter().all(|&p| p <= self.lower)
        {
            let shift = preceding_shift(self.section, self.lower, self.stride);
            for call in part {
                let direct = self.forward_direct(call, shift);
                debug_assert_eq!(direct.then_some(u64::MAX), self.direct_slack(call, crossing));
                if !direct {
                    need(call);
                }
            }
            return u64::MAX;
        }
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
    pub fn reserve<T>(&self, crossing: &mut u64, mut scan: impl FnMut(u64) -> (T, usize, u64)) -> (T, usize, u64) {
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
/// Exact routing result for a concrete layout.
pub struct Route {
    pub ppc64: bald_elf_ppc64::ThunkPolicy,
    pub counts: Vec<Vec<usize>>,
    pub groups: Vec<RoutedGroup>,
    /// The pads some veneer goes through.
    pub pads: Pads,
}
/// One planned thunk group's out-of-range (site, target) branches, in
/// relocation order across `parts`, and its targets in order of first use.
pub struct RoutedGroup {
    pub island: IslandRef,
    pub parts: Vec<Vec<(u64, u64)>>,
    pub targets: Vec<u64>,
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
    placements: &[Placements],
    veneers: &mut Vec<Veneer>,
    veneer_route: &mut CallRoutes,
    islands: &Islands,
    route: &Route,
    range: i64,
) -> anyhow::Result<()> {
    if !veneer_route.is_empty() {
        return Err(bald_error::internal("aarch64 veneer redirects were finalized twice"));
    }
    let pads = islands.pad_addresses(outsecs, placements);
    let pads: FxHashMap<u64, u64> = pads.into_iter().map(|(_, _, target, pad)| (target, pad)).collect();
    let groups = par
        .iter(&route.groups)
        .map_par(|par, group| group_routes(par, outsecs, placements, islands, group, range, &pads, route.ppc64))
        .collect::<Vec<_>>();
    let mut redirects = Vec::with_capacity(groups.len());
    let mut aliased = Vec::new();
    let shares = sharing_addresses(outsecs);
    for (group, routed) in groups.into_iter().zip(&route.groups) {
        let (mut group_redirects, group_veneers) = group?;
        let output = islands.sections[routed.island.section].output;
        let osec = &outsecs[output];
        if shares[output.index()] {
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
        if !in_range(pad + 4, target, range.min(islands.range)) {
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
    placements: &[Placements],
    islands: &Islands,
    group: &RoutedGroup,
    range: i64,
    pads: &FxHashMap<u64, u64>,
    policy: bald_elf_ppc64::ThunkPolicy,
) -> anyhow::Result<GroupRoutes> {
    if group.targets.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let section = &islands.sections[group.island.section];
    let capacity = section.counts[group.island.group];
    let range = if section.wide[group.island.group] { range } else { range.min(islands.range) };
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
mod tests;
