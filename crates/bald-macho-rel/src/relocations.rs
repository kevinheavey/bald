use anyhow::{Result, bail};

use bald_macho_core::{Arch, MachoPlacements};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, OutputSectionId, OutputSymbolId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_rel_support::{OutSect, field_is_plain_integer, is_subtractor};
use bald_macho_types::{
    ARM_NORMALIZED_SCATTERED, ARM_RELOC_BR24, ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF,
    ARM_RELOC_PAIR, ARM_RELOC_SECTDIFF, ARM_RELOC_VANILLA, ARM_THUMB_32BIT_BRANCH, ARM_THUMB_RELOC_BR22,
    ARM64_RELOC_ADDEND, RelocationInfo,
};
use bald_ragged_table::RaggedTable;
use rustc_hash::FxHashSet;

use crate::reachability::Reachability;

#[expect(clippy::too_many_arguments, reason = "partial relocation dependencies remain explicit")]
pub(super) fn rewrite(
    objects: &[MachoObject],
    arch: Arch,
    live: &Reachability,
    place: &MachoPlacements,
    folded: &FxHashSet<AtomId>,
    out: &mut [OutSect],
    out_number: &[u32],
    symbol_map: &RaggedTable<Option<OutputSymbolId>>,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<()> {
    for (object_index, object) in objects.iter().enumerate() {
        let mut arm_ranges = None;
        for (section_index, section) in object.sections.iter().enumerate() {
            let atom = AtomId::from_indices_unchecked(object_index, section_index);
            // A coalesced literal's representative carries the relocations.
            let Some(placement) = place.get(atom).filter(|_| !folded.contains(&atom)) else {
                continue;
            };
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
                    rewrite_external(
                        object,
                        ObjectId::from_usize_unchecked(object_index),
                        section,
                        relocation,
                        r_address,
                        symbol_map,
                        &mut out[placement.out_sec.index()],
                        reuse,
                    )?;
                    continue;
                }
                rewrite_section(site, arch, live, place, out_number, out, reuse)?;
            }
        }
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "the current symbol mapping and cache are independent inputs")]
fn rewrite_external(
    object: &MachoObject,
    object_index: ObjectId,
    section: &MachoSection,
    relocation: &RelocationInfo,
    r_address: i32,
    symbol_map: &RaggedTable<Option<OutputSymbolId>>,
    output: &mut OutSect,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<()> {
    let symbol_id = SymbolId::from_raw(relocation.symbolnum());
    let Some(new) = symbol_map[object_index.index()].get(symbol_id.index()).copied().flatten() else {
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
        let value = value.wrapping_add(correction);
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
            symbol_map,
            &mut out[site.output_index.index()],
            reuse,
        )?;
    }
    out[site.output_index.index()].relocs.push(pair_record);
    Ok(())
}

fn arm_mov_imm(word: u32, thumb: bool) -> u16 {
    if thumb {
        (((word & 0xf) << 12) | ((word & 0x0400) << 1) | ((word >> 20) & 0x0700) | ((word >> 16) & 0xff)) as u16
    } else {
        (((word >> 4) & 0xf000) | (word & 0x0fff)) as u16
    }
}

fn arm_set_mov_imm(word: u32, thumb: bool, value: u16) -> u32 {
    let value = u32::from(value);
    if thumb {
        (word & !0x70ff_040f)
            | ((value >> 12) & 0xf)
            | ((value >> 1) & 0x0400)
            | ((value & 0x0700) << 20)
            | ((value & 0xff) << 16)
    } else {
        (word & !0x000f_0fff) | ((value & 0xf000) << 4) | (value & 0x0fff)
    }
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
            symbol_map,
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

fn arm_branch_disp(word: u32, thumb: bool) -> i64 {
    if thumb {
        let s = (word >> 10) & 1;
        let i1 = 1 ^ s ^ ((word >> 29) & 1);
        let i2 = 1 ^ s ^ ((word >> 27) & 1);
        let bits = (s << 24) | (i1 << 23) | (i2 << 22) | ((word & 0x3ff) << 12) | ((word >> 15) & 0xffe);
        i64::from((bits << 7) as i32 >> 7)
    } else {
        let disp = i64::from((word << 8) as i32 >> 6);
        disp + if word & 0xfe00_0000 == 0xfa00_0000 { i64::from((word >> 23) & 2) } else { 0 }
    }
}

fn arm_set_branch_disp(word: u32, thumb: bool, blx: bool, disp: i128) -> Option<u32> {
    let limit = if thumb { 1 << 24 } else { 1 << 25 };
    let alignment = if thumb != blx { 2 } else { 4 };
    if !(-limit..limit).contains(&disp) || disp % alignment != 0 {
        return None;
    }
    let bits = disp as u32;
    if thumb {
        let s = (bits >> 24) & 1;
        let j1 = 1 ^ s ^ ((bits >> 23) & 1);
        let j2 = 1 ^ s ^ ((bits >> 22) & 1);
        Some(
            (word & !0x2fff_07ff)
                | (s << 10)
                | ((bits >> 12) & 0x3ff)
                | (j1 << 29)
                | (j2 << 27)
                | ((bits & 0xffe) << 15),
        )
    } else if blx {
        Some((word & !0x01ff_ffff) | ((bits & 2) << 23) | ((bits >> 2) & 0x00ff_ffff))
    } else {
        Some((word & 0xff00_0000) | ((bits >> 2) & 0x00ff_ffff))
    }
}

#[cfg(test)]
mod arm_tests {
    use super::*;
    use bald_macho_input::parse_bytes;

    fn put(bytes: &mut [u8], offset: usize, value: u32) {
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn get(bytes: &[u8], offset: usize) -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    }

    fn object(text: &[u32], target_size: usize, data_size: usize, relocs: &[(u32, u32)], external: bool) -> Vec<u8> {
        let segment_size = 56 + 3 * 68;
        let data_start = 28 + segment_size + 24;
        let text_size = text.len() * 4;
        let reloc_start = data_start + text_size + target_size + data_size;
        let sym_start = reloc_start + relocs.len() * 8;
        let strings = if external { &b"\0_ext\0"[..] } else { &b"\0"[..] };
        let str_start = sym_start + if external { 12 } else { 0 };
        let mut bytes = vec![0; str_start + strings.len()];
        put(&mut bytes, 0, bald_macho_types::MH_MAGIC);
        put(&mut bytes, 4, bald_macho_types::CPU_TYPE_ARM as u32);
        put(&mut bytes, 8, 9);
        put(&mut bytes, 12, bald_macho_types::MH_OBJECT);
        put(&mut bytes, 16, 2);
        put(&mut bytes, 20, (segment_size + 24) as u32);
        put(&mut bytes, 28, bald_macho_types::LC_SEGMENT);
        put(&mut bytes, 32, segment_size as u32);
        put(&mut bytes, 28 + 48, 3);
        for (index, (name, segment, address, size, offset)) in [
            ("__text", "__TEXT", 0, text_size, data_start),
            ("__target", "__TEXT", text_size, target_size, data_start + text_size),
            ("__data", "__DATA", text_size + target_size, data_size, data_start + text_size + target_size),
        ]
        .into_iter()
        .enumerate()
        {
            let section = 28 + 56 + index * 68;
            bytes[section..section + name.len()].copy_from_slice(name.as_bytes());
            bytes[section + 16..section + 16 + segment.len()].copy_from_slice(segment.as_bytes());
            put(&mut bytes, section + 32, address as u32);
            put(&mut bytes, section + 36, size as u32);
            put(&mut bytes, section + 40, offset as u32);
            put(&mut bytes, section + 44, 2);
            if index < 2 {
                put(&mut bytes, section + 56, 0x8000_0400);
            }
        }
        put(&mut bytes, 28 + 56 + 48, reloc_start as u32);
        put(&mut bytes, 28 + 56 + 52, relocs.len() as u32);
        let symtab = 28 + segment_size;
        put(&mut bytes, symtab, bald_macho_types::LC_SYMTAB);
        put(&mut bytes, symtab + 4, 24);
        put(&mut bytes, symtab + 8, sym_start as u32);
        put(&mut bytes, symtab + 12, u32::from(external));
        put(&mut bytes, symtab + 16, str_start as u32);
        put(&mut bytes, symtab + 20, strings.len() as u32);
        for (index, &word) in text.iter().enumerate() {
            put(&mut bytes, data_start + index * 4, word);
        }
        for (index, &(first, second)) in relocs.iter().enumerate() {
            put(&mut bytes, reloc_start + index * 8, first);
            put(&mut bytes, reloc_start + index * 8 + 4, second);
        }
        if external {
            put(&mut bytes, sym_start, 1);
            put(&mut bytes, sym_start + 4, 1); // N_UNDF | N_EXT
        }
        bytes[str_start..].copy_from_slice(strings);
        bytes
    }

    #[test]
    fn merges_real_arm_scattered_pairs_and_branches() {
        let first = object(&[0; 6], 32, 8, &[], false);
        let second = object(
            &[u32::MAX, 0x70ff_f64f, 0xeb00_0002, 0xebff_fffb, 0xf802_f000, 0xe800_f000],
            8,
            4,
            &[
                (0xa200_0000, 24), // SECTDIFF: target + 7 - data
                (0xa100_0000, 32),
                (0xa900_0004, 24), // Thumb MOVW HALF_SECTDIFF
                (0xa100_ffff, 32),
                (8, (u32::from(ARM_RELOC_BR24) << 28) | (2 << 25) | (1 << 24) | 2),
                (12, (u32::from(ARM_RELOC_BR24) << 28) | (2 << 25) | (1 << 24) | (1 << 27)),
                (16, (u32::from(ARM_THUMB_RELOC_BR22) << 28) | (2 << 25) | (1 << 24) | 2),
                (20, (u32::from(ARM_THUMB_RELOC_BR22) << 28) | (2 << 25) | (1 << 24) | 2),
            ],
            true,
        );
        let mut objects =
            [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
        let bytes = bald_test_support_par::par(|par| {
            crate::build_reusing(
                par,
                &mut objects,
                (2, 0x0009_0000, 0x0009_0000),
                false,
                false,
                false,
                (false, 15),
                None,
            )
        })
        .unwrap();
        let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
        let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
        let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 32;
        let subtrahend = merged.sections.iter().find(|s| s.sectname == "__data").unwrap().addr as u32 + 8;
        let contents = merged.section_bytes(text);
        let relocated = u32::MAX.wrapping_add(target.wrapping_sub(24)).wrapping_sub(subtrahend.wrapping_sub(32));
        assert_eq!(get(contents, 24), relocated);
        assert_eq!(text.reloc_value(0) as u32, target);
        assert_eq!(text.reloc_value(1) as u32, subtrahend);
        assert_eq!(text.reloc_value(2) as u32, target);
        assert_eq!(text.reloc_value(3) as u32, subtrahend);
        let mov = arm_mov_imm(get(contents, 28), true) as u32;
        assert_eq!((text.relocs[3].symbolnum() & 0xffff) << 16 | mov, relocated);
        let local_site = text.addr as i64 + 32;
        assert_eq!(local_site + 8 + arm_branch_disp(get(contents, 32), false), i64::from(target));
        let extern_site = text.addr as i64 + 36;
        assert_eq!(extern_site + 8 + arm_branch_disp(get(contents, 36), false), 0);
        assert!(text.relocs[5].is_extern());
        let thumb_site = text.addr as i64 + 40;
        assert_eq!(thumb_site + 4 + arm_branch_disp(get(contents, 40), true), i64::from(target));
        let blx_site = text.addr as i64 + 44;
        assert_eq!(((blx_site + 4) & !3) + arm_branch_disp(get(contents, 44), true), i64::from(target));
        // Check the actual on-disk scattered bit and type, not just normalized entries.
        let reloff = get(&bytes, 28 + 56 + 48) as usize;
        assert_eq!(get(&bytes, reloff) & 0xff00_0000, 0xa200_0000);
        assert_eq!(get(&bytes, reloff + 24) & 0xff00_0000, 0xa100_0000);
    }

    #[test]
    fn merges_local_mov_pair_and_scattered_pointer_addends() {
        let first = object(&[0; 3], 32, 8, &[], false);
        let second = object(
            &[0xe300_000c, 15, 4],
            8,
            4,
            &[
                (0, (u32::from(ARM_RELOC_HALF) << 28) | 2),
                (0, (u32::from(ARM_RELOC_PAIR) << 28) | 0x00ff_ffff),
                (0xa000_0004, 12),
                (0xe000_0008, 12),
            ],
            false,
        );
        let mut objects =
            [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
        let bytes = bald_test_support_par::par(|par| {
            crate::build_reusing(
                par,
                &mut objects,
                (2, 0x0009_0000, 0x0009_0000),
                false,
                false,
                false,
                (false, 15),
                None,
            )
        })
        .unwrap();
        let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
        let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
        let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 32;
        let contents = merged.section_bytes(text);
        let mov = u32::from(arm_mov_imm(get(contents, 12), false));
        assert_eq!((text.reloc_value(1) as u32 & 0xffff) << 16 | mov, target);
        assert_eq!(get(contents, 16), target + 3);
        assert_eq!(get(contents, 20), target - (text.addr as u32 + 20));
        assert_eq!(text.reloc_value(2) as u32, target);
        assert_eq!(text.reloc_value(3) as u32, target);
        let reloff = get(&bytes, 28 + 56 + 48) as usize;
        assert_eq!(get(&bytes, reloff + 12), 0x10ff_ffff);
    }

    #[test]
    fn scattered_difference_with_plain_pair_rebases_implicit_zero() {
        let first = object(&[0], 4, 4, &[], false);
        let second = object(
            &[8],
            4,
            4,
            &[(0xa200_0000, 4), (0, (u32::from(ARM_RELOC_PAIR) << 28) | (2 << 25) | 0x00ff_ffff)],
            false,
        );
        let mut objects =
            [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
        let bytes = bald_test_support_par::par(|par| {
            crate::build_reusing(
                par,
                &mut objects,
                (2, 0x0009_0000, 0x0009_0000),
                false,
                false,
                false,
                (false, 15),
                None,
            )
        })
        .unwrap();
        let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
        let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
        let target = merged.sections.iter().find(|s| s.sectname == "__target").unwrap().addr as u32 + 4;
        let subtrahend = text.addr as u32 + 4;
        assert_eq!(get(merged.section_bytes(text), 4), target - subtrahend + 4);
        assert_eq!(text.reloc_value(0) as u32, target);
        assert_eq!(text.reloc_value(1) as u32, subtrahend);
        let reloff = get(&bytes, 28 + 56 + 48) as usize;
        assert_eq!(get(&bytes, reloff + 8), 0xa100_0000);
    }

    #[test]
    fn keeps_external_movt_addend_in_instruction_and_pair() {
        let first = object(&[0], 4, 4, &[], false);
        let second = object(
            &[0xe341_0234],
            4,
            4,
            &[
                (0, (u32::from(ARM_RELOC_HALF) << 28) | (1 << 27) | (1 << 25)),
                (0xbeef, (u32::from(ARM_RELOC_PAIR) << 28) | (1 << 25) | 0x00ff_ffff),
            ],
            true,
        );
        let mut objects =
            [parse_bytes("first.o".into(), &first).unwrap(), parse_bytes("second.o".into(), &second).unwrap()];
        let bytes = bald_test_support_par::par(|par| {
            crate::build_reusing(
                par,
                &mut objects,
                (2, 0x0009_0000, 0x0009_0000),
                false,
                false,
                false,
                (false, 15),
                None,
            )
        })
        .unwrap();
        let merged = parse_bytes("merged.o".into(), &bytes).unwrap();
        let text = merged.sections.iter().find(|s| s.sectname == "__text").unwrap();
        assert_eq!(get(merged.section_bytes(text), 4), 0xe341_0234);
        assert!(text.relocs[0].is_extern());
        assert_eq!(text.reloc_value(1) as u32 & 0xffff, 0xbeef);
        let reloff = get(&bytes, 28 + 56 + 48) as usize;
        assert_eq!(get(&bytes, reloff + 8), 0xbeef);
    }

    #[test]
    fn arm_branch_encodings_keep_mode_and_reject_overflow() {
        for (word, thumb, blx, displacement) in [
            (0xeb00_0000, false, false, -28i128),
            (0xfa00_0000, false, true, 14),
            (0xf800_f000, true, false, -26),
            (0xe800_f000, true, true, 28),
        ] {
            let encoded = arm_set_branch_disp(word, thumb, blx, displacement).unwrap();
            assert_eq!(arm_branch_disp(encoded, thumb), displacement as i64);
            assert_eq!(
                encoded & if thumb { 0xd000_f800 } else { 0xfe00_0000 },
                word & if thumb { 0xd000_f800 } else { 0xfe00_0000 }
            );
        }
        assert!(arm_set_branch_disp(0xeb00_0000, false, false, 1 << 25).is_none());
        assert!(arm_set_branch_disp(0xe800_f000, true, true, 2).is_none());
    }
}
