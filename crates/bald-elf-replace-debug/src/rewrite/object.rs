/// Whether a patch describes the object laid out as `laid` afresh: one it
/// lays out again, and an unchanged object it adds sections to, whose old
/// units describe those as the full link dropped them (at no address).
fn described(old: &Old, laid: &bald_elf_replace_plan::Laid) -> bool {
    old.present.is_none() || laid.live.iter().any(|&live| live)
}

/// The debug contributions a patch empties: an object it does not describe
/// afresh keeps its own as they are. (The state records an object's others
/// too, where a quiet edit of it writes: `bald_elf_replace_again`.)
fn gone(old: &Old, described: bool) -> impl Iterator<Item = &(Vec<u8>, u64, u64)> {
    let all = if described { &old.debug[..] } else { &[][..] };
    all.iter().filter(|(name, _, _)| RECORDED.contains(&name.as_slice()))
}

/// Resolve a relocation in an appended debug contribution.
#[inline(always)]
fn resolve_symbol(
    object: &Object<'_>,
    old: &Old,
    laid: &bald_elf_replace_plan::Laid,
    sections: &[usize],
    starts: &[(usize, u64)],
    s: usize,
) -> Result<Resolved, String> {
    let symbol = (object.symbols.get(s)).ok_or("a debug relocation names no symbol")?;
    let section = symbol.shndx as usize;
    if symbol.in_section() {
        if let Some(j) = sections.iter().position(|&i| i == section) {
            return Ok(Resolved::Offset(starts[j].1 + symbol.value));
        }
        // What an unchanged object has in the image stays where it is.
        if let Some(&address) = old.present.as_ref().and_then(|present| present.get(&section)) {
            return Ok(Resolved::Address(address + symbol.value));
        }
        // A section that stays folded is where its twin is, as a
        // full link describes it, though the patch writes none of it.
        let placed = |section| laid.live.get(section).copied().unwrap_or(false) || laid.verify.contains(&section);
        if let Some(address) = (laid.address.get(section).copied().flatten()).filter(|_| placed(section)) {
            return Ok(Resolved::Address(address + symbol.value));
        }
    }
    Ok(match laid.targets.get(s).copied().flatten() {
        Some(target) if symbol.binding() != STB_LOCAL && !target.weak_undefined => Resolved::Address(target.address),
        _ => Resolved::Discarded,
    })
}
