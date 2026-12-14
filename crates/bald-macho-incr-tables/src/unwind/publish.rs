#[inline(always)]
fn publish_table(
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    section: &bald_macho_core::OutSec,
    blob: Vec<u8>,
) -> Result<(), String> {
    if blob.len() > section.extent.allocated() as usize {
        return Err("__unwind_info has no room left".into());
    }
    // The header advertises the table, not the reserve after it. A full
    // link sizes the section to its estimate, zero-padding the table; keep
    // that size unless the table outgrew it, as a reader stops at the
    // advertised size and would miss the entries past it.
    let size = blob.len() as u64;
    let mut padded = blob;
    padded.resize(section.extent.allocated() as usize, 0);
    overlay.write(u64::from(section.offset), &padded).ok_or("__unwind_info lies outside the file")?;
    let header = section_header(image, &section.segname, &section.sectname).ok_or("missing __unwind_info header")?;
    let advertised = overlay.peek(header + 40, 8).and_then(|bytes| read_u64_le(&bytes, 0));
    let advertised = advertised.ok_or("the __unwind_info header cannot be read")?;
    if size > advertised {
        overlay.write(header + 40, &size.to_le_bytes()).ok_or("__unwind_info header cannot be updated")?;
    }
    Ok(())
}

/// The file offset of the `section_64` header naming `segname,sectname`.
fn section_header(image: &OutputImage, segname: &str, sectname: &str) -> Option<u64> {
    let mut index = 0;
    for segment in &image.segments {
        let count = read_u32_le(&image.head, segment.command + 64)? as usize;
        for i in 0..count {
            let section = image.sections.get(index)?;
            index += 1;
            if section.segname == segname && section.sectname == sectname {
                return Some((segment.command + 72 + i * 80) as u64);
            }
        }
    }
    None
}
