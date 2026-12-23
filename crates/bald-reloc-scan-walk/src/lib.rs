//! Which input sections a relocation scan visits, and how.
#![forbid(unsafe_code)]
use anyhow::Result;
use bald_elf_abi::Shdr;
use bald_elf_types::SHF_ALLOC;
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, ScanTargets};
use std::ops::Range;

/// What the scan of a file does with a section.
pub trait Sections {
    /// An `.eh_frame` section, which has a parser of its own.
    fn frames(&mut self, shndx: usize) -> Result<()>;
    /// Any other section with an output section. `loaded`: both are loaded.
    fn section(&mut self, shndx: usize, loaded: bool) -> Result<()>;
}

/// Visit the given sections of a file in order, except the dropped and the
/// merged ones. `outputs` are the flags of the output sections.
#[inline(always)]
pub fn walk<T: Sections>(
    target: &mut T,
    placements: ScanTargets<'_>,
    sections: Range<usize>,
    outputs: &[u64],
    headers: &[Shdr],
) -> Result<()> {
    let Range { start: mut shndx, end } = sections;
    assert!(shndx <= end && end <= placements.indices().end);
    while shndx < end {
        visit(target, placements, shndx, outputs, headers)?;
        shndx += 1;
    }
    Ok(())
}

#[inline(always)]
fn visit<T: Sections>(
    target: &mut T,
    placements: ScanTargets<'_>,
    shndx: usize,
    outputs: &[u64],
    headers: &[Shdr],
) -> Result<()> {
    let place = placements.get(shndx).unwrap();
    if place == DROPPED || place == MERGE_SEC {
        return Ok(());
    }
    if place == EH_FRAME_SEC {
        return target.frames(shndx);
    }
    // A script can put an unloaded input (`.note.stapsdt`, by `.note.*`) in a
    // loaded output. As in GNU ld and LLD, its words keep their link-time
    // values: the loader has nothing to relocate there.
    let flags = outputs[place.output_index()] & headers[shndx].sh_flags;
    target.section(shndx, flags & SHF_ALLOC != 0)
}
