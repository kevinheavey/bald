//! Which contributions of an object a patch can edit in place.
use crate::{Slot, contribution_crcs};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA};
use bald_pe_write_prepare::Prepared;

/// Where section `si` lies in the image, if a patch can edit it in its slot.
fn output(object: &CoffObject<'_>, oi: usize, si: usize, prepared: &Prepared<'_>, image: &[u8]) -> Option<usize> {
    let sh = &object.sections[si];
    let placement = prepared.placements[oi][si];
    let unique = object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 && image.len() <= 1 << 20;
    if matches!(prepared.comdats[oi][si], Some(bald_pe_comdat::Comdat::Leader { selection, .. }) if !selection.is_any() && !(unique && selection == bald_pe_comdat::LeaderMode::NO_DUPLICATES))
    {
        return None;
    }
    let name = object.section_name_at(si);
    let editable = [b".text".as_slice(), b".data", b".rdata"]
        .iter()
        .any(|prefix| name == *prefix || name.strip_prefix(*prefix).is_some_and(|tail| tail.starts_with(b"$")));
    if !editable
        || placement.dropped()
        || placement.folded
        || sh.size_of_raw_data == 0
        || sh.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0
    {
        return None;
    }
    let output = (prepared.outsecs[placement.out.index()].file_off + placement.off) as usize;
    output.checked_add(sh.size_of_raw_data as usize).filter(|&end| end <= image.len()).map(|_| output)
}

/// How much [`crate::write_slot`] writes for the object's slots, at least.
pub fn least_len(object: &CoffObject<'_>, oi: usize, prepared: &Prepared<'_>, image: &[u8]) -> usize {
    (0..object.sections.len())
        .filter(|&si| output(object, oi, si, prepared, image).is_some())
        .map(|si| 72 + object.relocs(si).len() * 16)
        .sum()
}

pub fn slots(
    object: &CoffObject<'_>,
    oi: usize,
    prepared: &Prepared<'_>,
    image: &[u8],
    protected: Option<usize>,
    crcs: &[bald_pdb_model::SectionCrc],
) -> Vec<Slot> {
    let mut slots = Vec::new();
    let mut crc_for = contribution_crcs(crcs);
    for (si, sh) in object.sections.iter().enumerate() {
        let Some(output) = output(object, oi, si, prepared, image) else { continue };
        let len = sh.size_of_raw_data as usize;
        let mut windows: Vec<_> = object
            .relocs(si)
            .map(|r| {
                let at = r.virtual_address as usize;
                bald_pe_relocation_routing::relocation_window(object.header.machine, r.rtype, at, len)
            })
            .collect();
        if let Some(at) = protected {
            let end = at.saturating_add(4);
            if at < output + len && end > output {
                windows.push((at.saturating_sub(output), end.min(output + len) - output));
            }
        }
        let (crc, crc_at) = crc_for(si);
        slots.push(Slot {
            crc,
            crc_at,
            section: si,
            output,
            len,
            capacity: bald_pe_write_plan::incremental_slot(object, si) as usize,
            fill: if prepared.outsecs[prepared.placements[oi][si].out.index()].chars & IMAGE_SCN_CNT_CODE == 0 {
                0
            } else if prepared.arm64 {
                0xd420_0020
            } else {
                0xcccc_cccc
            },
            windows,
        });
    }
    slots
}
