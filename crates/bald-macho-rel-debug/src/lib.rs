//! Rebase DWARF section references that Mach-O assemblers resolve without
//! relocations. Code addresses continue through the ordinary relocation pass.
use anyhow::{Context, Result, ensure};
use bald_macho_core::MachoPlacements;
use bald_macho_ids::AtomId;
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_rel_support::OutSect;
use gimli::{AttributeValue, DebugAbbrev, DebugInfo, DebugTypes, EndianSlice, LittleEndian};
use rustc_hash::FxHashMap;
mod apple;
mod line;

/// Where one object's DWARF sections lie in their output sections. Read once:
/// an object has a section for each function, and debug information refers to
/// these for every name.
struct Bases<'a>(FxHashMap<&'a str, u64>);
impl<'a> Bases<'a> {
    fn new(object: &'a MachoObject<'_>, oi: usize, place: &MachoPlacements) -> Self {
        let mut bases = FxHashMap::default();
        for (si, section) in object.sections.iter().enumerate() {
            if section.in_segment(bald_macho_types::Segment::Dwarf) {
                bases
                    .entry(section.sectname.as_str())
                    .or_insert_with(|| place.get(AtomId::from_indices_unchecked(oi, si)).map_or(0, |p| p.offset));
            }
        }
        Self(bases)
    }
    fn of(&self, name: &str) -> u64 {
        self.0.get(name).copied().unwrap_or(0)
    }
}
fn patch(bytes: &mut [u8], at: usize, width: usize, delta: u64) -> Result<()> {
    if delta == 0 {
        return Ok(());
    }
    let field = bytes
        .get_mut(at..at.checked_add(width).context("DWARF offset overflow")?)
        .context("DWARF offset is outside its section")?;
    match width {
        4 => {
            let v = u32::from_le_bytes(field.try_into()?);
            field.copy_from_slice(
                &u32::try_from(u64::from(v).checked_add(delta).context("DWARF offset overflow")?)?.to_le_bytes(),
            );
        }
        8 => {
            let v = u64::from_le_bytes(field.try_into()?);
            field.copy_from_slice(&v.checked_add(delta).context("DWARF offset overflow")?.to_le_bytes());
        }
        _ => anyhow::bail!("unsupported DWARF section offset width {width}"),
    }
    Ok(())
}
fn contribution<'a>(
    out: &'a mut [OutSect],
    place: &MachoPlacements,
    oi: usize,
    si: usize,
    section: &MachoSection,
) -> Result<&'a mut [u8]> {
    let p = place.get(AtomId::from_indices_unchecked(oi, si)).context("missing DWARF placement")?;
    let at = usize::try_from(p.offset)?;
    let end = at.checked_add(usize::try_from(section.size)?).context("DWARF size overflow")?;
    out[p.out_sec.index()].bytes.get_mut(at..end).context("DWARF contribution outside output")
}
#[expect(clippy::wildcard_enum_match_arm)]
fn target(value: AttributeValue<EndianSlice<'_, LittleEndian>>, version: u16) -> Option<&'static str> {
    match value {
        AttributeValue::DebugStrRef(_) => Some("__debug_str"),
        AttributeValue::DebugLineStrRef(_) => Some("__debug_line_str"),
        AttributeValue::DebugInfoRef(_) => Some("__debug_info"),
        AttributeValue::DebugLineRef(_) => Some("__debug_line"),
        AttributeValue::DebugStrOffsetsBase(_) => Some("__debug_str_offs"),
        AttributeValue::DebugAddrBase(_) => Some("__debug_addr"),
        AttributeValue::LocationListsRef(_) => Some(if version >= 5 { "__debug_loclists" } else { "__debug_loc" }),
        AttributeValue::RangeListsRef(_) => Some(if version >= 5 { "__debug_rnglists" } else { "__debug_ranges" }),
        AttributeValue::DebugLocListsBase(_) => Some("__debug_loclists"),
        AttributeValue::DebugRngListsBase(_) => Some("__debug_rnglists"),
        AttributeValue::DebugMacinfoRef(_) => Some("__debug_macinfo"),
        AttributeValue::DebugMacroRef(_) => Some("__debug_macro"),
        _ => None,
    }
}
/// Correct only implicit section references, avoiding fields that already have
/// explicit Mach-O relocations. All parsing uses the unmodified input bytes.
pub fn rebase(objects: &[MachoObject<'_>], place: &MachoPlacements, out: &mut [OutSect]) -> Result<()> {
    for (oi, object) in objects.iter().enumerate() {
        rebase_object(object, oi, place, out)
            .with_context(|| format!("{}: cannot read its debug information", object.name))?;
    }
    apple::merge(objects, place, out)
}
/// Correct one object's references. Its sections that all start their output
/// sections keep every offset, so they are not even read: a lone or first
/// object costs nothing, whatever its debug sections hold.
fn rebase_object(object: &MachoObject<'_>, oi: usize, place: &MachoPlacements, out: &mut [OutSect]) -> Result<()> {
    let is_dwarf = |s: &MachoSection| s.in_segment(bald_macho_types::Segment::Dwarf);
    let moved = object.sections.iter().enumerate().any(|(si, section)| {
        is_dwarf(section) && place.get(AtomId::from_indices_unchecked(oi, si)).is_some_and(|p| p.offset != 0)
    });
    if !moved {
        return Ok(());
    }
    let bases = Bases::new(object, oi, place);
    let abbrev = object.sections.iter().find(|s| is_dwarf(s) && s.sectname == "__debug_abbrev");
    for (si, section) in object.sections.iter().enumerate() {
        if !section.in_segment(bald_macho_types::Segment::Dwarf) {
            continue;
        }
        if matches!(section.sectname.as_str(), "__debug_info" | "__debug_types") {
            let abbrev = DebugAbbrev::new(abbrev.map_or(&[], |s| object.section_bytes(s)), LittleEndian);
            let explicit = explicit_fields(section);
            // Units next to each other can share one large table.
            let mut table = None;
            let mut apply = |unit: gimli::UnitHeader<EndianSlice<'_, LittleEndian>>| -> Result<()> {
                let bytes = contribution(out, place, oi, si, section)?;
                let unit_start = unit.offset().0;
                let width = usize::from(unit.format().word_size());
                let abbrev_at =
                    unit_start + unit.format().initial_length_size() as usize + if unit.version() >= 5 { 4 } else { 2 };
                patch(bytes, abbrev_at, width, bases.of("__debug_abbrev"))?;
                let offset = unit.debug_abbrev_offset();
                let known = table.take().filter(|&(at, _)| at == offset);
                let (_, abbreviations) = &*table.insert(match known {
                    Some(known) => known,
                    None => (offset, unit.abbreviations(&abbrev)?),
                });
                let mut entries = unit.entries_raw(abbreviations, None)?;
                while !entries.is_empty() {
                    let Some(abbreviation) = entries.read_abbreviation()? else {
                        continue;
                    };
                    for spec in abbreviation.attributes() {
                        let at = unit_start + entries.next_offset().0;
                        let attribute = entries.read_attribute(*spec)?;
                        if let Some(name) = target(attribute.value(), unit.version()) {
                            if explicit.binary_search(&at).is_ok() {
                                continue;
                            }
                            let end = unit_start + entries.next_offset().0;
                            // DW_FORM_indirect's ULEB form precedes its fixed-size value.
                            ensure!(end >= at + width, "invalid DWARF section reference");
                            patch(bytes, end - width, width, bases.of(name))?;
                        }
                    }
                }
                Ok(())
            };
            if section.sectname == "__debug_info" {
                let info = DebugInfo::new(object.section_bytes(section), LittleEndian);
                let mut units = info.units();
                while let Some(unit) = units.next()? {
                    apply(unit)?;
                }
            } else {
                let types = DebugTypes::new(object.section_bytes(section), LittleEndian);
                let mut units = types.units();
                while let Some(unit) = units.next()? {
                    apply(unit)?;
                }
            }
        }
        if section.sectname == "__debug_line" {
            line::rebase(
                object.section_bytes(section),
                contribution(out, place, oi, si, section)?,
                bases.of("__debug_str"),
                bases.of("__debug_line_str"),
            )?;
        }
        if matches!(section.sectname.as_str(), "__debug_aranges" | "__debug_pubnames" | "__debug_pubtypes") {
            let source = object.section_bytes(section);
            let bytes = contribution(out, place, oi, si, section)?;
            let mut start = 0;
            while start < source.len() {
                let (length, width, header) = initial_length(source, start)?;
                patch(bytes, start + header + 2, width, bases.of("__debug_info"))?;
                start = start.checked_add(header + length).context("DWARF index size overflow")?;
                ensure!(start <= source.len(), "truncated DWARF public/arange index");
            }
        }
        if section.sectname == "__debug_names" {
            names(
                object.section_bytes(section),
                contribution(out, place, oi, si, section)?,
                bases.of("__debug_info"),
                bases.of("__debug_str"),
            )?;
        }
        if section.sectname == "__debug_str_offs" {
            let source = object.section_bytes(section);
            let bytes = contribution(out, place, oi, si, section)?;
            let mut start = 0;
            while start < source.len() {
                let (length, width, header) = initial_length(source, start)?;
                let end = start.checked_add(header + length).context("DWARF offset overflow")?;
                ensure!(end <= source.len(), "truncated DWARF string offsets");
                for at in (start + header + 4..end).step_by(width) {
                    patch(bytes, at, width, bases.of("__debug_str"))?;
                }
                start = end;
            }
        }
        if section.sectname == "__debug_frame" {
            frames(
                object.section_bytes(section),
                contribution(out, place, oi, si, section)?,
                &explicit_fields(section),
                bases.of("__debug_frame"),
            )?;
        }
    }
    Ok(())
}
/// Offsets of the fields that relocations fill, sorted.
fn explicit_fields(section: &MachoSection) -> Vec<usize> {
    let mut fields: Vec<_> = section.relocs.iter().map(|r| r.r_address as usize).collect();
    fields.sort_unstable();
    fields
}
/// Each FDE names its CIE by offset in `__debug_frame`. A CIE has an all-ones
/// id in that field instead.
fn frames(source: &[u8], bytes: &mut [u8], explicit: &[usize], own: u64) -> Result<()> {
    let mut start = 0;
    while start < source.len() {
        let (length, width, header) = initial_length(source, start)?;
        let at = start + header;
        let end = at.checked_add(length).context("DWARF frame overflow")?;
        ensure!(end <= source.len(), "truncated DWARF frame");
        // A zero length pads or ends the section. `own` is 0 in the first object.
        if length != 0 && own != 0 {
            let id = source.get(at..at + width).filter(|_| width <= length).context("truncated DWARF frame")?;
            if id.iter().any(|&b| b != 0xff) && explicit.binary_search(&at).is_err() {
                patch(bytes, at, width, own)?;
            }
        }
        start = end;
    }
    Ok(())
}
fn initial_length(bytes: &[u8], at: usize) -> Result<(usize, usize, usize)> {
    let length = u32::from_le_bytes(bytes.get(at..at + 4).context("truncated DWARF length")?.try_into()?);
    if length == u32::MAX {
        Ok((
            usize::try_from(u64::from_le_bytes(
                bytes.get(at + 4..at + 12).context("truncated DWARF64 length")?.try_into()?,
            ))?,
            8,
            12,
        ))
    } else {
        Ok((length as usize, 4, 4))
    }
}

fn u32_at(bytes: &[u8], at: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(bytes.get(at..at + 4).context("truncated DWARF index")?.try_into()?))
}
fn names(source: &[u8], bytes: &mut [u8], info: u64, strings: u64) -> Result<()> {
    let mut start = 0;
    while start < source.len() {
        let (length, width, prefix) = initial_length(source, start)?;
        let end = start.checked_add(prefix + length).context("DWARF names overflow")?;
        ensure!(end <= source.len(), "truncated DWARF names");
        let header = start + prefix + 4;
        let cus = u32_at(source, header)? as usize;
        let local_types = u32_at(source, header + 4)? as usize;
        let foreign_types = u32_at(source, header + 8)? as usize;
        let buckets = u32_at(source, header + 12)? as usize;
        let count = u32_at(source, header + 16)? as usize;
        let augmentation = u32_at(source, header + 24)? as usize;
        let mut at = header + 28 + augmentation;
        for _ in 0..cus + local_types {
            patch(bytes, at, width, info)?;
            at += width;
        }
        at = at.checked_add(foreign_types * 8 + buckets * 4 + count * 4).context("DWARF names arrays overflow")?;
        for _ in 0..count {
            ensure!(at + width <= end, "truncated DWARF names string offsets");
            patch(bytes, at, width, strings)?;
            at += width;
        }
        start = end;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_debug_section_of_a_name_gives_the_offset() {
        let mut object = MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64);
        let names = [
            ("__TEXT", "__debug_str"),
            ("__DWARF", "__debug_info"),
            ("__DWARF", "__debug_str"),
            ("__DWARF", "__debug_abbrev"),
            ("__DWARF", "__debug_str"),
            ("__DWARF", "__debug_abbrev"),
        ];
        object.sections.clear();
        for (segment, section) in names {
            object.sections.extend(MachoObject::empty(bald_macho_types::CPU_TYPE_ARM64).sections);
            let last = object.sections.last_mut().unwrap();
            last.segname = bald_macho_section_name::SectionName::literal(segment);
            last.sectname = bald_macho_section_name::SectionName::literal(section);
        }
        let mut place = MachoPlacements::new([names.len()]);
        for si in 0..names.len() {
            // The first `__debug_abbrev` has no place, and counts all the same.
            let placement = bald_macho_core::Placement {
                out_sec: bald_macho_ids::OutputSectionId::from_usize_unchecked(0),
                offset: si as u64 * 10,
            };
            place.set(AtomId::from_indices_unchecked(0, si), (si != 3).then_some(placement));
        }
        let bases = Bases::new(&object, 0, &place);
        for (name, offset) in [("__debug_info", 10), ("__debug_str", 20), ("__debug_abbrev", 0), ("__debug_line", 0)] {
            assert_eq!(bases.of(name), offset, "{name}");
        }
    }
}
