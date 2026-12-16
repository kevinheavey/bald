use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_macho_commands::out_sec_number;
use bald_macho_core::{MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSectionId, ObjectId, OutputSectionId};
use bald_macho_input::MachoObject;

pub fn translate_input_address(
    object: &MachoObject<'_>,
    placements: &MachoPlacements,
    out_secs: &[OutSec],
    sec_order: &[OutputSectionId],
    object_id: ObjectId,
    value: u64,
) -> Result<Option<(u8, u64)>> {
    // A section holding the address wins over an empty one starting there;
    // an empty section holds only its own start.
    let mut holder = None;
    for (section_index, section) in object.sections.iter().enumerate() {
        let end = section.addr.checked_add(section.size).context("Mach-O input section address range overflows u64")?;
        if (section.addr..end).contains(&value) {
            holder = Some(section_index);
            break;
        }
        if section.size == 0 && value == section.addr && holder.is_none() {
            holder = Some(section_index);
        }
    }
    if let Some(section_index) = holder {
        let section = &object.sections[section_index];
        let Some(placement) =
            placements.get(AtomId::new(object_id, InputSectionId::from_usize_unchecked(section_index)))
        else {
            return Ok(None);
        };
        let output =
            out_secs.get(placement.out_sec.index()).context("Mach-O placement references a missing output section")?;
        let address = output
            .addr
            .checked_add(placement.offset)
            .and_then(|address| address.checked_add(value - section.addr))
            .context("Mach-O translated symbol address overflows u64")?;
        return Ok(Some((
            u8::try_from(out_sec_number(sec_order, placement.out_sec))
                .map_err(|e| int_context(e, "Mach-O section number exceeds u8"))?,
            address,
        )));
    }
    Ok(None)
}
