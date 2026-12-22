//! GNU's explicit output address may precede its aligned input contents.
use anyhow::Result;
use bald_arithmetic::checked_align_up_pow2;
use bald_input_storage::LinkStorage;
use bald_layout_bin_types::Bin;

#[cold]
pub fn pad<'link>(storage: &'link LinkStorage, bin: &mut Bin<'link>, starts: &[(String, u64)]) -> Result<()> {
    let mut padding = Vec::new();
    for (name, address) in starts {
        for (index, section) in bin.outsecs.secs.iter_mut().enumerate() {
            // A description's own replay pads its inputs.
            if section.name.as_ref() != name.as_bytes()
                || section.backend_metadata.produced()
                || section.script_index().is_some()
            {
                continue;
            }
            if section.size == 0 {
                // GNU drops the empty output, but its marker symbols keep
                // the requested VMA and any input-alignment padding below.
                if section.inputs.unique() {
                    continue;
                }
                section.addr = *address;
            }
            let aligned = checked_align_up_pow2(*address, section.align.max(1))
                .ok_or_else(|| anyhow::anyhow!("section input alignment overflows address space"))?;
            let pad = aligned - address;
            if pad != 0 && !padding.iter().any(|&(previous, _)| previous == index) {
                section.size = section
                    .size
                    .checked_add(pad)
                    .ok_or_else(|| anyhow::anyhow!("section input padding overflows size"))?;
                // A planned output's replay at its address moves the inputs.
                if !bin.script_plans.iter().any(|plan| plan.out_sec.index() == index) {
                    padding.push((index, pad));
                }
            }
        }
    }
    if padding.is_empty() {
        return Ok(());
    }
    for placements in &mut bin.placements {
        for placement in placements.iter_mut() {
            if let Some(output) = placement.out_sec.output_section()
                && let Some(&(_, pad)) = padding.iter().find(|&&(index, _)| index == output.index())
            {
                placement.offset += pad;
            }
        }
    }
    for index in 0..bin.merge.len() {
        let output = bin.merge[index].outsec;
        if let Some(&(_, pad)) = padding.iter().find(|&&(id, _)| id == output.index()) {
            bin.merge
                .rebase(storage, index, output, (0, u32::try_from(pad)?))
                .ok_or_else(|| anyhow::anyhow!("merged input padding overflows"))?;
        }
    }
    for group in 0..bin.merge_writes.groups().len() {
        let writes = &bin.merge_writes.groups()[group];
        if let Some(&(_, pad)) = padding.iter().find(|&&(index, _)| index == writes.outsec.index()) {
            let first = u64::from(writes.first_and_last().0.out_off) + pad;
            let output = writes.outsec;
            let size = bin.outsecs.secs[output].size;
            bin.merge_writes.move_group(group, output, u32::try_from(first)?, size)?;
        }
    }
    bin.merge_writes.check_overlaps()?;
    if let Some(common) = bin.common_sec
        && let Some(&(_, pad)) = padding.iter().find(|&&(index, _)| index == common.index())
    {
        for (_, offset) in &mut bin.common_offsets {
            *offset += pad;
        }
    }
    Ok(())
}
