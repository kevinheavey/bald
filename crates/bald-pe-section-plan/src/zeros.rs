//! Keeping zero storage last in an output section, where it takes no room in the file.
use crate::SectionPlan;
use bald_arithmetic::align_up_pow2;
use bald_pe_write_types::OutputSectionId;

/// Zero storage from `start` on in an output section went up by `shift`.
pub struct Moved {
    pub out: OutputSectionId,
    pub start: u64,
    pub shift: u64,
}

impl Moved {
    /// Correct an offset in the output section.
    pub fn follow(&self, offset: &mut u64) {
        if *offset >= self.start {
            *offset += self.shift;
        }
    }
}

/// Append data to an output section, before the zero storage that ends it, if any.
pub fn append(sections: &mut SectionPlan<'_>, out: OutputSectionId, align: u64, size: u64) -> (u64, Option<Moved>) {
    let section = &mut sections.outsecs[out.index()];
    let start = section.raw_size();
    let zeros = start != section.size;
    let offset = align_up_pow2(if zeros { start } else { section.size }, align);
    section.align = section.align.max(align);
    section.has_raw = true;
    if !zeros {
        section.size = offset + size;
        section.initialized_size = None;
        return (offset, None);
    }
    let shift = align_up_pow2(offset + size - start, section.align);
    section.size += shift;
    section.initialized_size = Some(offset + size);
    let moved = Moved { out, start, shift };
    for placement in sections.placements.iter_mut().flatten() {
        if !placement.dropped() && placement.out == out {
            moved.follow(&mut placement.off);
        }
    }
    (offset, Some(moved))
}
