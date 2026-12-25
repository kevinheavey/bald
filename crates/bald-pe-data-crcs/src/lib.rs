//! The CRCs a PDB keeps of the data of each section in the image.

use bald_coff::CoffObject;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::ParallelIterator as _;
use std::sync::atomic::{AtomicU32, Ordering};

pub struct DataCrcs {
    /// Each object's first section's slot.
    starts: Vec<usize>,
    crcs: Vec<AtomicU32>,
}

impl DataCrcs {
    /// None yet: relocation collects them, while the bytes are hot.
    pub fn new(par: &bald_par::Par, objects: &[CoffObject<'_>]) -> DataCrcs {
        let mut starts = Vec::with_capacity(objects.len());
        let mut total = 0;
        for object in objects {
            starts.push(total);
            total += object.sections.len();
        }
        // Filled by every worker: one that faults in or clears this many
        // pages alone holds up the link's relocation for as long.
        DataCrcs { starts, crcs: par.into_iter(0..total).map(|_| AtomicU32::new(0)).collect() }
    }

    /// Compute and keep the CRC of `object`'s section `section`.
    pub fn record(&self, objects: &[CoffObject<'_>], input: InputSectionRef) {
        let (object, section) = (input.object().index(), input.section().index());
        let header = &objects[object].sections[section];
        let crc = bald_pdb_model::data_crc(objects[object].data, header.pointer_to_raw_data, header.size_of_raw_data);
        self.crcs[self.starts[object] + section].store(crc, Ordering::Relaxed);
    }

    /// The CRC [`DataCrcs::record`] kept.
    pub fn get(&self, object: usize, section: usize) -> u32 {
        self.crcs[self.starts[object] + section].load(Ordering::Relaxed)
    }
}
