//! Keeping zero storage last in an output section, where it takes no room in the file.
use crate::SectionPlan;
use bald_arithmetic::align_up_pow2;
use bald_coff::CoffObject;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;

/// Zero storage from `start` on in an output section went up by `shift`.
struct Moved {
    out: OutputSectionId,
    start: u64,
    shift: u64,
}

/// Whether an input section past the initialized data ends that data and stays
/// there: an empty one, such as the `.data$z` that marks the end of a table.
pub fn stays(object: &CoffObject<'_>, section: usize) -> bool {
    let header = &object.sections[section];
    header.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0 && header.contribution_size() == 0
}

/// The zero storage that data appended to its output sections moved.
pub struct Moves<'a> {
    objects: &'a [CoffObject<'a>],
    moves: Vec<Moved>,
}

impl<'a> Moves<'a> {
    pub fn new(objects: &'a [CoffObject<'a>]) -> Self {
        Self { objects, moves: Vec::new() }
    }

    /// Correct an offset of zero storage in an output section.
    pub fn follow(&self, out: OutputSectionId, offset: &mut u64) {
        for moved in self.moves.iter().filter(|moved| moved.out == out) {
            if *offset >= moved.start {
                *offset += moved.shift;
            }
        }
    }

    /// Append data to an output section, before the zero storage that ends it, if any.
    pub fn append(
        &mut self,
        par: &bald_par::Par,
        sections: &mut SectionPlan<'_>,
        out: OutputSectionId,
        align: u64,
        size: u64,
    ) -> u64 {
        let section = &mut sections.outsecs[out.index()];
        let start = section.raw_size();
        let zeros = start != section.size;
        let offset = align_up_pow2(if zeros { start } else { section.size }, align);
        section.align = section.align.max(align);
        section.has_raw = true;
        if !zeros {
            section.size = offset + size;
            section.initialized_size = None;
            return offset;
        }
        let shift = align_up_pow2(offset + size - start, section.align);
        section.size += shift;
        section.initialized_size = Some(offset + size);
        par.iter_mut(&mut sections.placements).zip(self.objects).for_each(|(placements, object)| {
            for (index, placement) in placements.iter_mut().enumerate() {
                if !placement.dropped() && placement.out == out && placement.off >= start && !stays(object, index) {
                    placement.off += shift;
                }
            }
        });
        self.moves.push(Moved { out, start, shift });
        offset
    }
}
