//! Remap relocations and retained offsets for Mach-O partial links.
pub mod reachability;
use anyhow::{Result, bail};
use bald_macho_arm::{arm_branch_disp, arm_mov_imm, arm_set_branch_disp, arm_set_mov_imm};

use bald_macho_core::{Arch, MachoPlacements};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, OutputSectionId, OutputSymbolId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_rel_support::{OutSect, field_is_plain_integer, is_subtractor};
use bald_macho_types::{
    ARM_NORMALIZED_SCATTERED, ARM_RELOC_BR24, ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF,
    ARM_RELOC_PAIR, ARM_RELOC_SECTDIFF, ARM_RELOC_VANILLA, ARM_THUMB_32BIT_BRANCH, ARM_THUMB_RELOC_BR22,
    ARM64_RELOC_ADDEND, N_ARM_THUMB_DEF, Nlist64, RelocationInfo,
};
use bald_ragged_table::RaggedTable;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::reachability::Reachability;

#[expect(clippy::too_many_arguments, reason = "partial relocation dependencies remain explicit")]
pub fn rewrite(
    objects: &[MachoObject],
    arch: Arch,
    live: &Reachability,
    place: &MachoPlacements,
    folded: &FxHashSet<AtomId>,
    out: &mut [OutSect],
    out_number: &[u32],
    (symbol_map, kept_losers, symbols): (
        &RaggedTable<Option<OutputSymbolId>>,
        &FxHashMap<InputSymbolId, OutputSymbolId>,
        &[Nlist64],
    ),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<()> {
    // Where the relocations of each atom start, by output section.
    let mut runs = vec![Vec::new(); out.len()];
    for (object_index, object) in objects.iter().enumerate() {
        let mut arm_ranges = None;
        for (section_index, section) in object.sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(object_index, section_index);
            // A coalesced literal's representative carries the relocations.
            let Some(placement) = place.get(atom).filter(|_| !folded.contains(&atom)) else {
                continue;
            };
            if !section.relocs.is_empty() {
                let output = placement.out_sec.index();
                runs[output].push((placement.offset, out[output].relocs.len()));
            }
            for (relocation_index, relocation) in section.relocs.iter().enumerate() {
                if arch == Arch::Arm && relocation.r_type() == ARM_RELOC_PAIR {
                    continue;
                }
                let Some(within) = live.carved_offset(atom, relocation.r_address as u64) else {
                    continue;
                };
                let address = placement.offset + within;
                let self_delta = (out[placement.out_sec.index()].addr + address)
                    .wrapping_sub(section.addr.wrapping_add(relocation.r_address as u64));
                let Ok(r_address) = i32::try_from(address) else {
                    bail!(
                        "-r output section ({},{}) exceeds 2 GiB; relocation offsets cannot address it",
                        section.segname,
                        section.sectname,
                    );
                };
                let relocation_type = relocation.r_type();
                if arch == Arch::Arm64 && relocation_type == ARM64_RELOC_ADDEND {
                    out[placement.out_sec.index()].relocs.push(RelocationInfo { r_address, r_info: relocation.r_info });
                    continue;
                }
                let site = SectionRelocation {
                    object,
                    object_index: ObjectId::from_usize_unchecked(object_index),
                    section,
                    relocation,
                    relocation_type,
                    r_address,
                    address,
                    self_delta,
                    output_index: placement.out_sec,
                    drops_thumb_bit: arch == Arch::Arm
                        && drops_thumb_bit(object, relocation, &symbol_map[object_index], symbols),
                };
                if arch == Arch::Arm
                    && (arm_pair_lead(relocation_type)
                        || (!relocation.is_extern()
                            && (relocation.symbolnum() & ARM_NORMALIZED_SCATTERED != 0
                                || relocation.symbolnum() == 0 && relocation_type == ARM_RELOC_VANILLA))
                        || arm_branch(relocation_type))
                {
                    rewrite_arm(
                        site,
                        relocation_index,
                        live,
                        place,
                        out_number,
                        symbol_map,
                        out,
                        reuse,
                        &mut arm_ranges,
                    )?;
                    continue;
                }
                if relocation.is_extern() {
                    // An unwind entry describes the body beside it: a losing
                    // weak copy that survived keeps its own, not the winner's.
                    let unwind = section.is_section(bald_macho_types::SectionKind::EhFrame)
                        || section.is_section(bald_macho_types::SectionKind::CompactUnwind);
                    let loser = (unwind && !kept_losers.is_empty())
                        .then(|| {
                            let symbol = SymbolId::from_raw(relocation.symbolnum());
                            kept_losers.get(&InputSymbolId::new(ObjectId::from_usize_unchecked(object_index), symbol))
                        })
                        .flatten();
                    if site.drops_thumb_bit {
                        arm_field(site, out, relocation.field_width())?[0] &= !1;
                    }
                    rewrite_external(
                        object,
                        ObjectId::from_usize_unchecked(object_index),
                        section,
                        relocation,
                        r_address,
                        (symbol_map, loser.copied()),
                        &mut out[placement.out_sec.index()],
                        reuse,
                    )?;
                    continue;
                }
                rewrite_section(site, arch, live, place, out_number, out, reuse)?;
            }
        }
    }
    for (section, runs) in out.iter_mut().zip(&runs) {
        descend(&mut section.relocs, runs);
    }
    Ok(())
}

/// List the atoms' relocations from the last atom to the first, as clang's
/// assembler does. Readers can then find an atom's relocations by its address.
/// Those of one atom keep their order, which holds pairs together.
fn descend(relocs: &mut Vec<RelocationInfo>, runs: &[(u64, usize)]) {
    if runs.is_sorted_by(|before, after| before.0 >= after.0) {
        return;
    }
    let ends = runs.iter().skip(1).map(|run| run.1).chain([relocs.len()]);
    let mut ordered: Vec<_> = runs.iter().zip(ends).map(|(&(offset, start), end)| (offset, start..end)).collect();
    ordered.sort_by_key(|run| std::cmp::Reverse(run.0));
    *relocs = ordered.into_iter().flat_map(|(_, run)| &relocs[run]).copied().collect();
}

#[expect(clippy::too_many_arguments, reason = "the current symbol mapping and cache are independent inputs")]
fn rewrite_external(
    object: &MachoObject,
    object_index: ObjectId,
    section: &MachoSection,
    relocation: &RelocationInfo,
    r_address: i32,
    (symbol_map, loser): (&RaggedTable<Option<OutputSymbolId>>, Option<OutputSymbolId>),
    output: &mut OutSect,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<()> {
    let symbol_id = SymbolId::from_raw(relocation.symbolnum());
    let Some(new) = loser.or_else(|| symbol_map[object_index.index()].get(symbol_id.index()).copied().flatten()) else {
        bail!(
            "{}: relocation in ({},{}) names symbol {}, which the merged object has no entry for",
            object.name,
            section.segname,
            section.sectname,
            symbol_id.get(),
        );
    };
    let new = new.raw();
    if new > 0x00ff_ffff {
        bail!("-r output has more than 2^24 symbols");
    }
    output.relocs.push(bald_macho_partial_reuse::external(*relocation, new, r_address, reuse));
    Ok(())
}

#[derive(Clone, Copy)]
struct SectionRelocation<'a> {
    object: &'a MachoObject<'a>,
    object_index: ObjectId,
    section: &'a MachoSection,
    relocation: &'a RelocationInfo,
    relocation_type: u8,
    r_address: i32,
    address: u64,
    self_delta: u64,
    output_index: OutputSectionId,
    drops_thumb_bit: bool,
}

/// An address field naming a Thumb function its own object defines holds the
/// Thumb bit. When another object's ARM copy of that weak function is kept,
/// the bit would be read back as an addend, so it has to go.
fn drops_thumb_bit(
    object: &MachoObject,
    relocation: &RelocationInfo,
    symbol_map: &[Option<OutputSymbolId>],
    symbols: &[Nlist64],
) -> bool {
    if !relocation.is_extern()
        || relocation.pcrel()
        || !matches!(relocation.r_type(), ARM_RELOC_VANILLA | ARM_RELOC_HALF)
    {
        return false;
    }
    let index = SymbolId::from_raw(relocation.symbolnum()).index();
    let is_thumb = |symbol: &Nlist64| symbol.is_defined_sect() && symbol.n_desc & N_ARM_THUMB_DEF != 0;
    object.symbols.get(index).is_some_and(is_thumb)
        && (symbol_map.get(index).copied().flatten())
            .and_then(|kept| symbols.get(kept.raw() as usize))
            .is_some_and(|kept| !is_thumb(kept))
}

fn rewrite_section(
    site: SectionRelocation<'_>,
    arch: Arch,
    live: &Reachability,
    place: &MachoPlacements,
    out_number: &[u32],
    out: &mut [OutSect],
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<()> {
    let SectionRelocation {
        object,
        object_index,
        section,
        relocation,
        relocation_type,
        r_address,
        address,
        self_delta,
        output_index,
        ..
    } = site;
    let Some(target_section_id) = InputSectionId::from_macho_ordinal(relocation.symbolnum()) else {
        bail!(
            "{}: section-based relocation in ({},{}) names section 0",
            object.name,
            section.segname,
            section.sectname,
        );
    };
    if !field_is_plain_integer(arch, relocation_type) {
        return Err(bald_error::unsupported(format!(
            "{}: section-based relocation type {relocation_type} in ({},{}) is not supported by -r; its addend is encoded in instruction bits and cannot be rebased",
            object.name, section.segname, section.sectname,
        )));
    }
    let (target_delta, target_output) =
        section_delta(object, object_index, section, target_section_id, live, place, out)?;
    let field = address as usize;
    let width = relocation.field_width();
    if out[output_index.index()].zerofill || field + width > out[output_index.index()].bytes.len() {
        bail!(
            "{}: relocation at {:#x} in ({},{}) is outside the section",
            object.name,
            relocation.r_address,
            section.segname,
            section.sectname,
        );
    }
    let record = bald_macho_partial_reuse::field(
        &mut out[output_index.index()].bytes[field..field + width],
        target_delta,
        self_delta,
        is_subtractor(arch, relocation_type),
        relocation.pcrel(),
        RelocationInfo { r_address, r_info: (relocation.r_info & 0xff00_0000) | out_number[target_output.index()] },
        reuse,
    );
    out[output_index.index()].relocs.push(record);
    Ok(())
}

fn section_delta(
    object: &MachoObject<'_>,
    object_index: ObjectId,
    source: &MachoSection,
    target_id: InputSectionId,
    live: &Reachability,
    place: &MachoPlacements,
    out: &[OutSect],
) -> Result<(u64, OutputSectionId)> {
    let Some(target) = object.sections.get(target_id.index()) else {
        bail!(
            "{}: section-based relocation in ({},{}) names section {}, which does not exist",
            object.name,
            source.segname,
            source.sectname,
            target_id.get() + 1,
        );
    };
    let atom = AtomId::new(object_index, target_id);
    if live.carved_records.contains_key(&atom) {
        bail!(
            "{}: a relocation in ({},{}) points into ({},{}), whose records -r removes individually",
            object.name,
            source.segname,
            source.sectname,
            target.segname,
            target.sectname,
        );
    }
    let placement = place.get(atom).or_else(|| {
        let alias = live.debug_aliases.get(&atom)?;
        let mut placement = place.get(alias.target)?;
        placement.offset = placement.offset.wrapping_add_signed(alias.adjustment);
        Some(placement)
    });
    let Some(placement) = placement else {
        bail!(
            "{}: relocation in ({},{}) points into ({},{}), which -r drops",
            object.name,
            source.segname,
            source.sectname,
            target.segname,
            target.sectname,
        );
    };
    let delta = out[placement.out_sec.index()].addr.wrapping_add(placement.offset).wrapping_sub(target.addr);
    Ok((delta, placement.out_sec))
}

type ArmRanges = Vec<(u64, u64, InputSectionId)>;

fn arm_pair_lead(kind: u8) -> bool {
    matches!(kind, ARM_RELOC_SECTDIFF | ARM_RELOC_LOCAL_SECTDIFF | ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF)
}

fn arm_branch(kind: u8) -> bool {
    matches!(kind, ARM_RELOC_BR24 | ARM_THUMB_RELOC_BR22 | ARM_THUMB_32BIT_BRANCH)
}

/// Rebase the address naming a scattered relocation's atom, not the address
/// obtained after adding the relocation's addend.
fn arm_address(
    site: SectionRelocation<'_>,
    value: u32,
    live: &Reachability,
    place: &MachoPlacements,
    out: &[OutSect],
    ranges: &mut Option<ArmRanges>,
) -> Result<u32> {
    let ranges = ranges.get_or_insert_with(|| {
        let mut ranges: ArmRanges = site
            .object
            .sections
            .iter()
            .enumerate()
            .filter(|(_, s)| s.size != 0)
            .map(|(i, s)| (s.addr, s.addr.saturating_add(s.size), InputSectionId::from_usize_unchecked(i)))
            .collect();
        ranges.sort_unstable_by_key(|&(start, end, _)| (start, end));
        ranges
    });
    let address = u64::from(value);
    let index = ranges.partition_point(|&(start, _, _)| start <= address);
    let Some(&(start, _, section_id)) =
        index.checked_sub(1).and_then(|i| ranges.get(i)).filter(|&&(_, end, _)| address <= end)
    else {
        bail!("{}: ARM scattered relocation targets an unknown input address {value:#x}", site.object.name);
    };
    let atom = AtomId::new(site.object_index, section_id);
    let within = live.carved_offset(atom, address - start).ok_or_else(|| {
        anyhow::anyhow!("{}: ARM scattered relocation targets a removed record at {value:#x}", site.object.name)
    })?;
    let placement = place
        .get(atom)
        .or_else(|| {
            let alias = live.debug_aliases.get(&atom)?;
            let mut placement = place.get(alias.target)?;
            placement.offset = placement.offset.wrapping_add_signed(alias.adjustment);
            Some(placement)
        })
        .ok_or_else(|| {
            anyhow::anyhow!("{}: ARM scattered relocation targets a dropped input address {value:#x}", site.object.name)
        })?;
    let address = out[placement.out_sec.index()]
        .addr
        .checked_add(placement.offset)
        .and_then(|address| address.checked_add(within))
        .ok_or_else(|| anyhow::anyhow!("{}: ARM scattered relocation output address overflows", site.object.name))?;
    u32::try_from(address)
        .map_err(|_| anyhow::anyhow!("{}: ARM scattered relocation output address exceeds 32 bits", site.object.name))
}

/// Encode an actual scattered_relocation_info, rather than the normalized
/// RelocationInfo used inside the linker.
fn arm_scattered(reloc: RelocationInfo, address: u32, value: u32) -> Result<RelocationInfo> {
    if address > 0x00ff_ffff {
        bail!("-r ARM scattered relocation offset {address:#x} exceeds 24 bits");
    }
    let first = 0x8000_0000
        | (u32::from(reloc.pcrel()) << 30)
        | (u32::from(reloc.length()) << 28)
        | (u32::from(reloc.r_type()) << 24)
        | address;
    Ok(RelocationInfo { r_address: first as i32, r_info: value })
}

fn arm_field<'a>(site: SectionRelocation<'_>, out: &'a mut [OutSect], width: usize) -> Result<&'a mut [u8]> {
    let output = &mut out[site.output_index.index()];
    let start = usize::try_from(site.address).ok();
    let range = start.and_then(|start| start.checked_add(width).map(|end| start..end));
    if output.zerofill {
        bail!("{}: relocation in a zerofill section", site.object.name);
    }
    range.and_then(|range| output.bytes.get_mut(range)).ok_or_else(|| {
        anyhow::anyhow!(
            "{}: relocation at {:#x} in ({},{}) is outside the section",
            site.object.name,
            site.relocation.r_address,
            site.section.segname,
            site.section.sectname,
        )
    })
}

fn arm_section_delta(
    site: SectionRelocation<'_>,
    live: &Reachability,
    place: &MachoPlacements,
    out: &[OutSect],
) -> Result<(u64, OutputSectionId)> {
    let target = InputSectionId::from_macho_ordinal(site.relocation.symbolnum()).ok_or_else(|| {
        anyhow::anyhow!(
            "{}: ARM relocation in ({},{}) names section 0",
            site.object.name,
            site.section.segname,
            site.section.sectname
        )
    })?;
    section_delta(site.object, site.object_index, site.section, target, live, place, out)
}

#[expect(clippy::too_many_arguments, reason = "ARM relocation rewriting needs the placement and symbol maps")]
fn rewrite_arm(
    site: SectionRelocation<'_>,
    index: usize,
    live: &Reachability,
    place: &MachoPlacements,
    out_number: &[u32],
    symbol_map: &RaggedTable<Option<OutputSymbolId>>,
    out: &mut [OutSect],
    reuse: Option<&bald_relink_reuse::Session>,
    ranges: &mut Option<ArmRanges>,
) -> Result<()> {
    if arm_pair_lead(site.relocation_type) {
        return rewrite_arm_pair(site, index, live, place, out_number, symbol_map, out, reuse, ranges);
    }
    if arm_branch(site.relocation_type) {
        return rewrite_arm_branch(site, index, live, place, out_number, symbol_map, out, reuse, ranges);
    }
    if site.relocation_type != ARM_RELOC_VANILLA {
        bail!("{}: unsupported scattered ARM relocation type {}", site.object.name, site.relocation_type);
    }
    // R_ABS carries its input address in the field, not in reloc_values;
    // the output field still holds the copied input bytes here.
    let input = if !site.relocation.is_extern() && site.relocation.symbolnum() == 0 {
        let bytes = arm_field(site, out, site.relocation.field_width())?;
        let mut value = 0u32;
        for (i, &b) in bytes.iter().enumerate() {
            value |= u32::from(b) << (8 * i);
        }
        value
    } else {
        site.section.reloc_value(index) as u32
    };
    let target = arm_address(site, input, live, place, out, ranges)?;
    let record = arm_scattered(*site.relocation, site.r_address as u32, target)?;
    let field = arm_field(site, out, site.relocation.field_width())?;
    let record = bald_macho_partial_reuse::field(
        field,
        u64::from(target.wrapping_sub(input)),
        site.self_delta,
        false,
        site.relocation.pcrel(),
        record,
        reuse,
    );
    out[site.output_index.index()].relocs.push(record);
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "paired ARM relocations share placement and symbol maps")]
fn rewrite_arm_pair(
    site: SectionRelocation<'_>,
    index: usize,
    live: &Reachability,
    place: &MachoPlacements,
    out_number: &[u32],
    symbol_map: &RaggedTable<Option<OutputSymbolId>>,
    out: &mut [OutSect],
    reuse: Option<&bald_relink_reuse::Session>,
    ranges: &mut Option<ArmRanges>,
) -> Result<()> {
    let relocation = site.relocation;
    let pair = site.section.relocs[index + 1];
    let scattered = !relocation.is_extern() && relocation.symbolnum() & ARM_NORMALIZED_SCATTERED != 0;
    let pair_scattered = pair.symbolnum() & ARM_NORMALIZED_SCATTERED != 0;
    let half = matches!(site.relocation_type, ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF);
    let difference =
        matches!(site.relocation_type, ARM_RELOC_SECTDIFF | ARM_RELOC_LOCAL_SECTDIFF | ARM_RELOC_HALF_SECTDIFF);
    if difference && !scattered {
        bail!("{}: ARM section difference relocation is not scattered", site.object.name);
    }

    let (target_delta, lead) = if scattered {
        let input = site.section.reloc_value(index) as u32;
        let target = arm_address(site, input, live, place, out, ranges)?;
        (target.wrapping_sub(input), Some(arm_scattered(*relocation, site.r_address as u32, target)?))
    } else if relocation.is_extern() {
        (0, None)
    } else {
        let (delta, target) = arm_section_delta(site, live, place, out)?;
        (
            delta as u32,
            Some(RelocationInfo {
                r_address: site.r_address,
                r_info: (relocation.r_info & 0xff00_0000) | out_number[target.index()],
            }),
        )
    };

    let pair_input = site.section.reloc_value(index + 1) as u32;
    let mut output_pair_value = pair_input;
    let mut output_pair_scattered = pair_scattered;
    let mut correction = target_delta;
    if difference {
        // A non-scattered PAIR has no r_value; ld64 interprets it as zero.
        let input = if pair_scattered { pair_input } else { 0 };
        let target = arm_address(site, input, live, place, out, ranges)?;
        correction = correction.wrapping_sub(target.wrapping_sub(input));
        if pair_scattered || target != 0 {
            output_pair_scattered = true;
            output_pair_value = target;
        }
    }

    let other = if pair_scattered { pair.symbolnum() & 0xffff } else { pair_input & 0xffff };
    let bytes = arm_field(site, out, 4)?;
    let word = u32::from_le_bytes((&*bytes).try_into().unwrap());
    let (word, other) = if half {
        let upper = relocation.length() & 1 != 0;
        let thumb = relocation.length() & 2 != 0;
        let immediate = u32::from(arm_mov_imm(word, thumb));
        let value = if upper { (immediate << 16) | other } else { (other << 16) | immediate };
        let value = value.wrapping_add(correction) & if site.drops_thumb_bit { !1 } else { !0 };
        let immediate = if upper { value >> 16 } else { value };
        let other = if upper { value & 0xffff } else { value >> 16 };
        (arm_set_mov_imm(word, thumb, immediate as u16), other)
    } else {
        (word.wrapping_add(correction), other)
    };
    bytes.copy_from_slice(&word.to_le_bytes());

    let pair_record = if output_pair_scattered {
        let address = if half { other } else { pair.symbolnum() & 0xffff };
        arm_scattered(pair, address, output_pair_value)?
    } else {
        let address = if half { (pair_input & !0xffff) | other } else { pair_input };
        RelocationInfo { r_address: address as i32, r_info: (pair.r_info & 0xff00_0000) | 0x00ff_ffff }
    };
    if let Some(lead) = lead {
        out[site.output_index.index()].relocs.push(lead);
    } else {
        rewrite_external(
            site.object,
            site.object_index,
            site.section,
            relocation,
            site.r_address,
            (symbol_map, None),
            &mut out[site.output_index.index()],
            reuse,
        )?;
    }
    out[site.output_index.index()].relocs.push(pair_record);
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "ARM branches use the same placement and symbol maps")]
fn rewrite_arm_branch(
    site: SectionRelocation<'_>,
    index: usize,
    live: &Reachability,
    place: &MachoPlacements,
    out_number: &[u32],
    symbol_map: &RaggedTable<Option<OutputSymbolId>>,
    out: &mut [OutSect],
    reuse: Option<&bald_relink_reuse::Session>,
    ranges: &mut Option<ArmRanges>,
) -> Result<()> {
    let relocation = site.relocation;
    let scattered = !relocation.is_extern() && relocation.symbolnum() & ARM_NORMALIZED_SCATTERED != 0;
    let (delta, record) = if scattered {
        let input = site.section.reloc_value(index) as u32;
        let target = arm_address(site, input, live, place, out, ranges)?;
        (i64::from(target) - i64::from(input), Some(arm_scattered(*relocation, site.r_address as u32, target)?))
    } else if relocation.is_extern() {
        (0, None)
    } else {
        let (delta, target) = arm_section_delta(site, live, place, out)?;
        (
            delta as i64,
            Some(RelocationInfo {
                r_address: site.r_address,
                r_info: (relocation.r_info & 0xff00_0000) | out_number[target.index()],
            }),
        )
    };

    let input_pc = site.section.addr + relocation.r_address as u64;
    let output_pc = out[site.output_index.index()].addr + site.address;
    let bytes = arm_field(site, out, 4)?;
    let word = u32::from_le_bytes((&*bytes).try_into().unwrap());
    let thumb = site.relocation_type != ARM_RELOC_BR24;
    let blx = if thumb { word & 0xd000_0000 == 0xc000_0000 } else { word & 0xfe00_0000 == 0xfa00_0000 };
    let bias = if thumb { 4 } else { 8 };
    let pc = |address: u64| {
        let address = address + bias;
        if thumb && blx { address & !3 } else { address }
    };
    let old = arm_branch_disp(word, thumb);
    let mut displacement = i128::from(old) + i128::from(delta) + i128::from(pc(input_pc)) - i128::from(pc(output_pc));
    if relocation.is_extern() {
        // External ARM branch addends wrap around the instruction's range.
        // ld64 removes the corresponding range multiple when reading them.
        let input_wrap = arm_external_branch_wrap(input_pc, thumb)?;
        let output_wrap = arm_external_branch_wrap(output_pc, thumb)?;
        displacement = i128::from((displacement + i128::from(output_wrap) - i128::from(input_wrap)) as u32 as i32);
    }
    let word = arm_set_branch_disp(word, thumb, blx, displacement).ok_or_else(|| {
        anyhow::anyhow!(
            "{}: ARM branch relocation displacement {displacement} is misaligned or out of range",
            site.object.name
        )
    })?;
    bytes.copy_from_slice(&word.to_le_bytes());
    if let Some(record) = record {
        out[site.output_index.index()].relocs.push(record);
    } else {
        rewrite_external(
            site.object,
            site.object_index,
            site.section,
            relocation,
            site.r_address,
            (symbol_map, None),
            &mut out[site.output_index.index()],
            reuse,
        )?;
    }
    Ok(())
}

fn arm_external_branch_wrap(address: u64, thumb: bool) -> Result<u32> {
    let address = u32::try_from(address).map_err(|_| anyhow::anyhow!("-r ARM branch address exceeds 32 bits"))?;
    let limit = if thumb { 1u32 << 24 } else { 1u32 << 25 };
    Ok(if address > limit { address.wrapping_add(limit - 1) & !(2 * limit - 1) } else { 0 })
}
