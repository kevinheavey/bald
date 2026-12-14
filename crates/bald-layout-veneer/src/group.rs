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
