//! PE output-section placement (RVAs and file offsets), section numbering
//! and the base-relocation directory appended after layout.

use anyhow::{Context, Result};
use bald_coff_types::{IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SCN_MEM_READ};
use bald_error::implementation::integer_context as int_context;
use bald_pe_write_plan::OutSec;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_reloc::build_reloc;
use bald_pe_write_types::{
    OutputSectionId,
    bounds::{checked_align_up, checked_pe_size},
};
use rayon::prelude::*;
pub struct Rva(pub u64);
pub struct FileOffset(pub u64);

/// Only a flat mapping lets an RVA stand in for a raw file position.
///
/// ```compile_fail,E0308
/// use bald_pe_image_section_layout::{RawMapping, Rva};
/// fn misplaced(mapping: RawMapping) {
///     mapping.place(Rva(0x1000), Rva(0x2000), Ok).unwrap();
/// }
/// ```
pub struct RawMapping(bool);
impl RawMapping {
    #[inline]
    pub fn new(section_align: u64, file_align: u64) -> Self {
        Self(section_align < 0x1000 && section_align >= file_align)
    }

    #[inline]
    pub fn place(&self, rva: Rva, cursor: FileOffset, align: impl FnOnce(u64) -> Result<u64>) -> Result<FileOffset> {
        if self.0 { Ok(FileOffset(rva.0)) } else { align(cursor.0).map(FileOffset) }
    }
}
pub struct ImageLayout {
    pub headers_size: u64,
    pub explicit_reloc: Option<u64>,
    pub reloc_alignment: u64,
    next_rva: u64,
    pub next_file_offset: u64,
    image_end: u64,
}
impl ImageLayout {
    /// The prefix preceding deferred DWARF sections, for exact `.reloc` placement.
    pub fn prefix(&self, next_rva: u64, next_file_offset: u64) -> Self {
        Self {
            headers_size: self.headers_size,
            explicit_reloc: self.explicit_reloc,
            reloc_alignment: self.reloc_alignment,
            next_rva,
            next_file_offset,
            image_end: next_rva,
        }
    }
}
/// Normal output order ends in DWARF. Explicit section layouts retain their order.
pub fn debug_tail(
    par: &bald_par::Par,
    prepared: &Prepared<'_>,
    objects: &[bald_coff::CoffObject<'_>],
) -> Option<usize> {
    let first = prepared
        .order
        .iter()
        .position(|id| bald_coff_types::section_family::is_dwarf(&prepared.outsecs[id.index()].name))?;
    if !prepared.order[first..]
        .iter()
        .all(|id| bald_coff_types::section_family::is_dwarf(&prepared.outsecs[id.index()].name))
    {
        return None;
    }
    // An explicit /MERGE can put loaded data in a debug-named section. Keep that user-directed geometry; it is not a deferred DWARF tail.
    let dwarf: Vec<bool> =
        prepared.outsecs.iter().map(|out| bald_coff_types::section_family::is_dwarf(&out.name)).collect();
    let loaded = par.iter(objects).zip(&prepared.placements).any(|(object, places)| {
        places.iter().enumerate().any(|(si, place)| {
            !place.dropped() && !place.folded && dwarf[place.out.index()] && !object.is_kept_dwarf(si)
        })
    });
    (!loaded).then_some(first)
}
pub struct RelocLayout {
    pub directory: [u64; 2],
    pub image_end: u64,
}
/// `pe_offset`: where the PE header starts, after the DOS program.
fn place_sections(
    prepared: &mut Prepared<'_>,
    pe_offset: usize,
    reuse: Option<&bald_relink_reuse::Session>,
) -> Result<ImageLayout> {
    place_sections_impl::<false>(prepared, pe_offset, reuse, &[], &[], 0)
}
pub fn place_sections_at(
    prepared: &mut Prepared<'_>,
    pe_offset: usize,
    reuse: Option<&bald_relink_reuse::Session>,
    starts: &[(String, u64)],
    ids: &[(OutputSectionId, u64)],
    image_base: u64,
) -> Result<ImageLayout> {
    if starts.is_empty() && ids.is_empty() {
        return place_sections(prepared, pe_offset, reuse);
    }
    let mut layout = place_sections_impl::<true>(prepared, pe_offset, reuse, starts, ids, image_base)?;
    let reloc = starts.iter().rev().find(|(name, _)| name == ".reloc").map(|(_, address)| address).or_else(|| {
        ids.iter().find(|(id, _)| prepared.outsecs[id.index()].name == b".reloc").map(|(_, address)| address)
    });
    if let Some(address) = reloc {
        let rva = address.checked_sub(image_base).context("PE section address is below the image base")?;
        anyhow::ensure!(
            rva >= checked_align_up(layout.headers_size, prepared.sect_align)?,
            "PE section overlaps image headers"
        );
        anyhow::ensure!(rva % prepared.sect_align.max(4) == 0, "PE section address is not a multiple of its alignment");
        checked_pe_size(rva, "relocation RVA")?;
        layout.explicit_reloc = Some(rva);
    }
    Ok(layout)
}

fn place_sections_impl<const EXPLICIT: bool>(
    prepared: &mut Prepared<'_>,
    pe_offset: usize,
    reuse: Option<&bald_relink_reuse::Session>,
    starts: &[(String, u64)],
    ids: &[(bald_pe_write_types::OutputSectionId, u64)],
    image_base: u64,
) -> Result<ImageLayout> {
    // Only the sections the image keeps have headers. LLD sized the headers
    // before removing sections holding only empty chunks (LLD #39727), which
    // link.exe does not. Merged shadows have already joined their destination
    // and do not count.
    let section_count = if prepared.gnu_ld {
        prepared.order.len()
    } else {
        (prepared.outsecs.iter().enumerate())
            .filter(|(i, section)| {
                prepared.canonical(OutputSectionId::from_usize_unchecked(*i)).index() == *i && section.size != 0
            })
            .count()
    };
    // GNU ld sizes the headers exactly, with a slot for .reloc unless
    // relocations are disabled, and PE32's 224-byte optional header.
    let spare = match (prepared.reserves.is_empty(), prepared.gnu_ld && prepared.fixed) {
        (false, _) => 6,
        (true, true) => 0,
        (true, false) => 1,
    };
    let optional_header = if prepared.gnu_ld && prepared.i386 { 224 } else { 240 };
    let nsec_hint = section_count.checked_add(spare).context("PE section count overflows usize")?;
    let section_headers = u64::try_from(nsec_hint)
        .map_err(|e| int_context(e, "PE section count exceeds u64"))?
        .checked_mul(40)
        .context("PE section-header size overflows u64")?;
    let headers_size = u64::try_from(pe_offset + 4 + 20 + optional_header)
        .map_err(|e| int_context(e, "PE fixed-header size exceeds u64"))?
        .checked_add(section_headers)
        .context("PE header size overflows u64")?;
    let headers_size = checked_align_up(headers_size, prepared.file_align)?;
    let mut by_id = if ids.is_empty() { Vec::new() } else { vec![None; prepared.outsecs.len()] };
    for &(id, address) in ids {
        by_id[id.index()] = Some(address);
    }
    let mut rva = checked_align_up(headers_size, prepared.sect_align)?;
    let first_rva = rva;
    let mut file_offset = headers_size;
    let mut image_end = rva;
    let mut file_end = headers_size;
    let mapping = RawMapping::new(prepared.sect_align, prepared.file_align);
    for &index in &prepared.order {
        let section = prepared
            .outsecs
            .get_mut(index.index())
            .with_context(|| format!("PE section order references missing section {}", index.index()))?;
        let explicit = if EXPLICIT {
            starts
                .iter()
                .rev()
                .find(|(name, _)| name.as_bytes() == section.name)
                .map(|(_, address)| address)
                .or_else(|| by_id.get(index.index()).and_then(Option::as_ref))
                .map(|address| address.checked_sub(image_base).context("PE section address is below the image base"))
                .transpose()?
        } else {
            None
        };
        if let Some(address) = explicit {
            anyhow::ensure!(
                address >= checked_align_up(headers_size, prepared.sect_align)?,
                "PE section overlaps image headers"
            );
            anyhow::ensure!(
                address % prepared.sect_align == 0,
                "PE section address is not a multiple of its alignment"
            );
            rva = address;
        }
        let (end, addresses) = bald_layout_sequence::place(
            if explicit.is_some() { None } else { reuse },
            b"pe-virtual",
            rva,
            &[(
                if explicit.is_some() {
                    1
                } else {
                    // An input section aligned past /ALIGN keeps its
                    // alignment; LLD #137043 ignores it.
                    prepared.sect_align.max(section.align)
                },
                section.size,
            )],
        )?;
        section.rva = addresses[0];
        rva = end;
        if EXPLICIT {
            image_end = image_end.max(end);
        }
        if section.raw_size() != 0 {
            let size = checked_align_up(section.raw_size(), prepared.file_align)?;
            // Preserve direct mapping for compatible sub-page alignments. A larger file alignment needs sequential raw blocks to avoid rounding several RVAs to the same file offset.
            file_offset = mapping.place(Rva(section.rva), FileOffset(file_offset), Ok)?.0;
            let (end, addresses) =
                bald_layout_sequence::place(reuse, b"pe-file", file_offset, &[(prepared.file_align, size)])?;
            section.file_off = addresses[0];
            file_offset = end;
            if EXPLICIT {
                file_end = file_end.max(end);
            }
        } else {
            // Flat-mapped images require this equality even for virtual-only BSS.
            section.file_off = mapping.place(Rva(section.rva), FileOffset(0), Ok)?.0;
        }
        checked_pe_size(section.rva, "section RVA")?;
        checked_pe_size(section.size, "section size")
            .with_context(|| format!("output section {}", String::from_utf8_lossy(&section.name)))?;
        checked_pe_size(section.file_off, "section file offset")?;
    }
    if EXPLICIT {
        file_offset = file_end;
        prepared.order.sort_by_key(|id| prepared.outsecs[id.index()].rva);
        for pair in prepared.order.windows(2) {
            let first = &prepared.outsecs[pair[0].index()];
            let second = &prepared.outsecs[pair[1].index()];
            anyhow::ensure!(first.rva + first.size <= second.rva, "PE output sections overlap");
        }
    }
    let image_end = checked_align_up(if EXPLICIT { image_end } else { rva }, prepared.sect_align)?;
    // An empty output section left out of the image may still hold a
    // referenced zero-sized object (LLD #65855): give its symbols the first
    // section's address, aligned, nonzero and stable across relinks.
    for section in prepared.outsecs.iter_mut().filter(|section| section.size == 0 && section.rva == 0) {
        section.rva = first_rva;
    }
    checked_pe_size(headers_size, "header size")?;
    checked_pe_size(image_end, "image size")?;
    checked_pe_size(file_offset, "file size")?;
    usize::try_from(file_offset).map_err(|e| int_context(e, "PE file size exceeds usize"))?;
    bald_pe_directory_merge::place_virtual(prepared)?;
    Ok(ImageLayout {
        explicit_reloc: None,
        reloc_alignment: 1,
        headers_size,
        next_rva: if EXPLICIT { image_end } else { rva },
        next_file_offset: file_offset,
        image_end,
    })
}

/// A header number must fit both at initial layout and when appending .reloc.
pub fn next_section_number(index: usize) -> Result<u16, std::num::TryFromIntError> {
    u16::try_from(index.saturating_add(1))
}

/// Assign header numbers in place, retaining hidden ranges as unnumbered.
pub fn number_sections(prepared: &mut Prepared<'_>) -> Result<()> {
    for (index, &out) in prepared.order.iter().enumerate() {
        let number = next_section_number(index).map_err(|e| int_context(e, "too many PE output sections"))?;
        prepared.outsecs[out.index()].number = std::num::NonZeroU16::new(number);
    }
    number_merged(prepared);
    Ok(())
}

pub fn number_merged(prepared: &mut Prepared<'_>) {
    for (id, merged) in prepared.merged.iter().enumerate() {
        if let Some(merged) = merged {
            prepared.outsecs[id].number = prepared.outsecs[merged.target.index()].number;
        }
    }
}

pub fn append_base_relocations(
    par: &bald_par::Par,
    file: &mut bald_pe_image_buf::ImageBuf,
    prepared: &mut Prepared<'_>,
    layout: &ImageLayout,
    sites: &[(u64, u16)],
) -> Result<RelocLayout> {
    let bytes = build_reloc(par, sites)?;
    let size = u64::try_from(bytes.len()).map_err(|e| int_context(e, "PE relocation table exceeds u64"))?;
    if let Some((id, off, reserved)) = prepared.script_reloc {
        anyhow::ensure!(size == reserved, "PE scripted relocation storage changed");
        let section = &prepared.outsecs[id.index()];
        let at = usize::try_from(section.file_off + off)?;
        file.get_mut(at..at + bytes.len())
            .context("PE scripted relocation table exceeds image")?
            .copy_from_slice(&bytes);
        return Ok(RelocLayout {
            directory: if size == 0 { [0, 0] } else { [section.rva + off, size] },
            image_end: layout.image_end,
        });
    }
    if bytes.is_empty() {
        return Ok(RelocLayout { directory: [0, 0], image_end: layout.image_end });
    }

    let rva = match layout.explicit_reloc {
        Some(rva) => rva,
        None => checked_align_up(layout.next_rva, prepared.sect_align.max(layout.reloc_alignment))?,
    };
    let end = rva.checked_add(size).context("PE relocation image layout overflows u64")?;
    if layout.explicit_reloc.is_some() {
        for &index in &prepared.order {
            let section = &prepared.outsecs[index.index()];
            anyhow::ensure!(
                section.rva + section.size <= rva || end <= section.rva,
                "PE output sections overlap deferred .reloc"
            );
        }
    }
    let FileOffset(file_offset) = RawMapping::new(prepared.sect_align, prepared.file_align).place(
        Rva(rva),
        FileOffset(layout.next_file_offset),
        |at| checked_align_up(at, prepared.file_align),
    )?;
    let file_size = file_offset
        .checked_add(checked_align_up(size, prepared.file_align)?)
        .context("PE relocation file layout overflows u64")?;
    let image_end = checked_align_up(
        rva.checked_add(size).context("PE relocation image layout overflows u64")?,
        prepared.sect_align,
    )?
    .max(layout.image_end);
    checked_pe_size(rva, "relocation RVA")?;
    checked_pe_size(size, "relocation size")?;
    checked_pe_size(file_offset, "relocation file offset")?;
    checked_pe_size(file_size, "file size")?;
    checked_pe_size(image_end, "image size")?;
    let output_size = usize::try_from(file_size).map_err(|e| int_context(e, "PE file size exceeds usize"))?;
    let output_offset = usize::try_from(file_offset).map_err(|e| int_context(e, "PE file offset exceeds usize"))?;
    let number =
        next_section_number(prepared.order.len()).map_err(|e| int_context(e, "too many PE output sections"))?;
    prepared.outsecs.push(OutSec {
        number: std::num::NonZeroU16::new(number),
        name: b".reloc".to_vec(),
        chars: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_DISCARDABLE,
        align: 4.max(layout.reloc_alignment),
        size,
        rva,
        file_off: file_offset,
        has_raw: true,
        initialized_size: None,
    });
    let id = OutputSectionId::from_usize_unchecked(prepared.outsecs.len() - 1);
    // Section headers must ascend by address: an explicitly addressed
    // `.reloc` below other sections goes between them, as GNU ld puts it,
    // and the sections after it are renumbered.
    match prepared.order.iter().position(|other| prepared.outsecs[other.index()].rva > rva) {
        Some(at) if layout.explicit_reloc.is_some() => {
            prepared.order.insert(at, id);
            number_sections(prepared)?;
        }
        _ => prepared.order.push(id),
    }
    file.resize::<0>(output_size.max(file.len()));
    let end = output_offset.checked_add(bytes.len()).context("PE relocation output range overflows usize")?;
    file.get_mut(output_offset..end).context("PE relocation output range exceeds the image")?.copy_from_slice(&bytes);
    Ok(RelocLayout { directory: [rva, size], image_end })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_alignment_rejects_invalid_or_overflowing_inputs() {
        assert_eq!(checked_align_up(0x1001, 0x1000).unwrap(), 0x2000);
        assert!(checked_align_up(1, 0).is_err());
        assert!(checked_align_up(u64::MAX, 0x1000).is_err());
    }

    #[test]
    fn pe_size_check_enforces_the_format_boundary() {
        checked_pe_size(u64::from(u32::MAX), "test").unwrap();
        assert!(checked_pe_size(u64::from(u32::MAX) + 1, "test").is_err());
    }
}

#[cfg(test)]
mod numbering_tests;
