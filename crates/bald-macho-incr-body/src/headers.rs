#[inline(always)]
fn repair_headers(mini: &Mini, image: &OutputImage, relocated: &mut Relocated) -> Result<(), String> {
    if mini.alignments_changed {
        repair_alignments(mini, image, relocated)?;
    }
    Ok(())
}

/// Publish raised alignments before signing the changed header page.
fn repair_alignments(mini: &Mini, image: &OutputImage, relocated: &mut Relocated) -> Result<(), String> {
    let mut index = 0;
    for segment in &image.segments {
        let count = read_u32_le(&image.head, segment.command + 64).ok_or("bad section count")?;
        for i in 0..count as usize {
            let header = segment.command + 72 + i * 80;
            let section = image.sections.get(index).ok_or("missing section header")?;
            index += 1;
            let out = mini
                .out_secs
                .iter()
                .find(|out| out.segname == section.segname && out.sectname == section.sectname)
                .ok_or("missing output section")?;
            let size = out.extent.visible();
            if size != section.size && bald_macho_core::section_policy(&out.segname, &out.sectname, out.flags).exact() {
                relocated.writes.push(((header + 40) as u64, size.to_le_bytes().to_vec()));
            }
            if read_u32_le(&image.head, header + 52) != Some(out.align_pow2) {
                relocated.writes.push(((header + 52) as u64, out.align_pow2.to_le_bytes().to_vec()));
            }
        }
    }
    Ok(())
}
