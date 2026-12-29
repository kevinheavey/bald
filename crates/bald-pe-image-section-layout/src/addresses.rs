//! Addresses of output sections, one after another, in memory and in the file.

use crate::bounds::{checked_align_up, checked_pe_size};
use crate::{FileOffset, RawMapping, Rva};
use anyhow::{Context, Result, bail};
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::OutputSectionId;

/// Where the next section can go.
#[derive(Clone, Copy)]
pub struct Room {
    pub rva: u64,
    pub file_offset: u64,
}

/// How an image aligns its sections.
#[derive(Clone, Copy)]
pub struct Alignments {
    pub section: u64,
    pub file: u64,
    pub mapping: RawMapping,
}

/// Place `section` at the first multiple of `align` in `room`, and return what is left after it.
pub fn place_next(section: &mut OutSec, room: Room, align: u64, alignments: Alignments) -> Result<Room> {
    let rva = checked_align_up(room.rva, align)?;
    let end = rva.checked_add(section.size).context("PE section addresses overflow 64 bits")?;
    let raw = section.raw_size();
    let mut file_offset = room.file_offset;
    let start = if raw != 0 {
        // Preserve direct mapping for compatible sub-page alignments. A larger file alignment needs sequential raw blocks to avoid rounding several RVAs to the same file offset.
        let start = checked_align_up(alignments.mapping.start(Rva(rva), FileOffset(file_offset)).0, alignments.file)?;
        let size = checked_align_up(raw, alignments.file)?;
        file_offset = start.checked_add(size).context("PE section file offsets overflow 64 bits")?;
        start
    } else {
        // Flat-mapped images require this equality even for virtual-only BSS.
        alignments.mapping.start(Rva(rva), FileOffset(0)).0
    };
    checked_pe_size(rva, "section RVA")?;
    checked_pe_size(section.size, "section size")
        .with_context(|| format!("output section {}", String::from_utf8_lossy(&section.name)))?;
    checked_pe_size(start, "section file offset")?;
    section.rva = rva;
    section.file_off = start;
    Ok(Room { rva: end, file_offset })
}

/// Place the sections that `order` lists one after another, and return the room after the last.
pub fn place_in_order(
    outsecs: &mut [OutSec],
    order: &[OutputSectionId],
    mut room: Room,
    alignments: Alignments,
) -> Result<Room> {
    for &id in order {
        let Some(section) = outsecs.get_mut(id.index()) else {
            bail!("PE section order references a missing section");
        };
        // An input section aligned past /ALIGN keeps its alignment; LLD #137043 ignores it.
        let align = alignments.section.max(section.align);
        room = place_next(section, room, align, alignments)?;
    }
    Ok(room)
}

/// An empty output section left out of the image may still hold a referenced zero-sized object (LLD
/// #65855): give its symbols the first section's address, aligned, nonzero and stable across relinks.
pub fn place_empty(outsecs: &mut [OutSec], first: u64) -> Result<()> {
    for section in outsecs {
        if section.size == 0 && section.rva == 0 {
            section.rva = checked_align_up(first, section.align)?;
        }
    }
    Ok(())
}
